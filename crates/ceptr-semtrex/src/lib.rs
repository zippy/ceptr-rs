//! # Semantic Tree Regular Expressions (Semtrex)
//!
//! Semtrex provides a language for pattern matching on semantic trees, similar
//! to how regular expressions match text strings. A semtrex pattern is itself
//! a tree of match operators that compiles to a finite-state automaton (FSA)
//! and runs against a data tree.
//!
//! ## Modules
//!
//! - [`fsa`] — FSA state types and NFA compilation from semtrex trees.
//!   Based on Russ Cox's NFA construction for regular expressions, adapted
//!   for tree matching with descend/walk transitions.
//! - [`matcher`] — the matching engine that runs the compiled FSA against
//!   a data tree, with backtracking, capture groups, and walk support.
//! - [`parser`] — bidirectional conversion between semtrex trees and a
//!   text notation (e.g., `/A/(B*,C)` ↔ tree). Includes both `dump_semtrex`
//!   (tree→text) and `parse_semtrex` (text→tree).
//! - [`replace`] — match-based tree transformation: `embody_from_match`
//!   builds new trees from captured groups, `stx_replace` does
//!   walk-match-replace across a tree.
//!
//! ## Text Notation
//!
//! | Syntax | Meaning |
//! |--------|---------|
//! | `/SYM` | match symbol SYM at current level |
//! | `/SYM/CHILD` | match SYM with child CHILD |
//! | `A,B` | sequence: match A then B as siblings |
//! | `A\|B` | alternation: match A or B |
//! | `A*` | zero or more |
//! | `A+` | one or more |
//! | `A?` | zero or one |
//! | `.` | any symbol |
//! | `!SYM` | any symbol except SYM |
//! | `{A,B}` | symbol set |
//! | `SYM=42` | value literal |
//! | `SYM='x'` | char value literal |
//! | `SYM="hi"` | string value literal |
//! | `<GRP:...>` | capture group named GRP |
//! | `%...` | walk (depth-first search) |
//! | `//...` | descend one level |
//! | `~...` | negation |
//!
//! Maps from C: `semtrex.h`, `semtrex.c`.

pub mod fsa;
pub mod matcher;
pub mod parser;
pub mod replace;

pub use matcher::{t_match, t_matchr, MatchResult, MatchGroup};
pub use replace::{embody_from_match, find_group, get_matched_node, results_to_sem_map, stx_replace, stx_replace_subtree};

#[cfg(test)]
mod tests {
    use ceptr_tree::base_defs::*;
    use ceptr_tree::semantic::{SemanticID, SEM_TYPE_SYMBOL, semeq};
    use ceptr_tree::{NodeId, Surface, Tree};

    use crate::matcher;

    // Test symbols matching C spec (semtrex_spec.h lines 14-22)
    const SY0: SemanticID = SemanticID { context: 0, semtype: 0, id: 0 };
    const SY1: SemanticID = SemanticID { context: 0, semtype: 0, id: 1 };
    const SY11: SemanticID = SemanticID { context: 0, semtype: 0, id: 11 };
    const SY111: SemanticID = SemanticID { context: 0, semtype: 0, id: 111 };
    const SY2: SemanticID = SemanticID { context: 0, semtype: 0, id: 2 };
    const SY21: SemanticID = SemanticID { context: 0, semtype: 0, id: 21 };
    const SY22: SemanticID = SemanticID { context: 0, semtype: 0, id: 22 };
    const SY3: SemanticID = SemanticID { context: 0, semtype: 0, id: 3 };
    const SY4: SemanticID = SemanticID { context: 0, semtype: 0, id: 4 };
    const SY99: SemanticID = SemanticID { context: 0, semtype: 0, id: 99 };

    const TEST_STR_SYMBOL: SemanticID = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 1 };
    const TEST_INT_SYMBOL: SemanticID = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 2 };
    const TEST_GROUP_SYMBOL1: SemanticID = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 50 };
    const TEST_GROUP_SYMBOL2: SemanticID = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 51 };

    // Test symbols for structure matching (like C sX(A,...) etc)
    const A: SemanticID = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 100 };
    const B: SemanticID = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 101 };
    const C: SemanticID = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 102 };
    const D: SemanticID = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 103 };
    const E: SemanticID = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 104 };

    /// Build the test tree used throughout the C specs.
    /// Structure: TEST_STR_SYMBOL("t")
    ///   |-- sy1("t1")
    ///   |   +-- sy11("t11")
    ///   |       +-- sy111("t111")
    ///   |-- sy2("t2")
    ///   |   |-- sy21("t21")
    ///   |   +-- sy22("t22")
    ///   |-- sy3("t3")
    ///   +-- sy4("t4")
    fn make_test_tree(t: &mut Tree) -> NodeId {
        let root = t.new_root(TEST_STR_SYMBOL);
        *t.surface_mut(root) = Surface::String("t".into());

        let t1 = t.new_str(root, SY1, "t1");
        let t11 = t.new_str(t1, SY11, "t11");
        t.new_str(t11, SY111, "t111");

        let t2 = t.new_str(root, SY2, "t2");
        t.new_str(t2, SY21, "t21");
        t.new_str(t2, SY22, "t22");

        t.new_str(root, SY3, "t3");
        t.new_str(root, SY4, "t4");

        root
    }

    /// Build: /TEST_STR_SYMBOL/(sy1/sy11/sy111,sy2,sy3)
    fn make_test_semtrex(t: &mut Tree) -> NodeId {
        let root = t.new_root(SEMTREX_SYMBOL_LITERAL);
        t.new_symbol(root, SEMTREX_SYMBOL, TEST_STR_SYMBOL);

        let seq = t.new_child(root, SEMTREX_SEQUENCE);

        let s1 = t.new_child(seq, SEMTREX_SYMBOL_LITERAL);
        t.new_symbol(s1, SEMTREX_SYMBOL, SY1);

        let s11 = t.new_child(s1, SEMTREX_SYMBOL_LITERAL);
        t.new_symbol(s11, SEMTREX_SYMBOL, SY11);

        let s111 = t.new_child(s11, SEMTREX_SYMBOL_LITERAL);
        t.new_symbol(s111, SEMTREX_SYMBOL, SY111);

        let s2 = t.new_child(seq, SEMTREX_SYMBOL_LITERAL);
        t.new_symbol(s2, SEMTREX_SYMBOL, SY2);

        let s3 = t.new_child(seq, SEMTREX_SYMBOL_LITERAL);
        t.new_symbol(s3, SEMTREX_SYMBOL, SY3);

        root
    }

    /// Helper: create a symbol literal node (like _sl macro in C)
    fn sl(t: &mut Tree, parent: Option<NodeId>, sym: SemanticID) -> NodeId {
        let node = if let Some(p) = parent {
            t.new_child(p, SEMTREX_SYMBOL_LITERAL)
        } else {
            t.new_root(SEMTREX_SYMBOL_LITERAL)
        };
        t.new_symbol(node, SEMTREX_SYMBOL, sym);
        node
    }

    /// Helper: create a NOT symbol literal (like _sln macro in C)
    fn sln(t: &mut Tree, parent: Option<NodeId>, sym: SemanticID) -> NodeId {
        let node = if let Some(p) = parent {
            t.new_child(p, SEMTREX_SYMBOL_LITERAL_NOT)
        } else {
            t.new_root(SEMTREX_SYMBOL_LITERAL_NOT)
        };
        t.new_symbol(node, SEMTREX_SYMBOL, sym);
        node
    }

    /// Helper: create a symbol set literal (like __sl with count > 1)
    fn sl_set(t: &mut Tree, parent: Option<NodeId>, is_not: bool, syms: &[SemanticID]) -> NodeId {
        let sym = if is_not { SEMTREX_SYMBOL_LITERAL_NOT } else { SEMTREX_SYMBOL_LITERAL };
        let node = if let Some(p) = parent {
            t.new_child(p, sym)
        } else {
            t.new_root(sym)
        };
        let set = t.new_child(node, SEMTREX_SYMBOL_SET);
        for s in syms {
            t.new_symbol(set, SEMTREX_SYMBOL, *s);
        }
        node
    }

    /// Parse a semtrex pattern from text into a fresh tree, resolving the
    /// same test symbols as the hand-built patterns. Returns (tree, root).
    fn stx(pattern: &str) -> (Tree, NodeId) {
        use crate::parser::parse_semtrex;

        let resolve = |name: &str| -> Option<SemanticID> {
            match name {
                "sy0" => Some(SY0),
                "sy1" => Some(SY1),
                "sy2" => Some(SY2),
                "sy3" => Some(SY3),
                "sy4" => Some(SY4),
                "sy11" => Some(SY11),
                "sy21" => Some(SY21),
                "sy22" => Some(SY22),
                "sy99" => Some(SY99),
                "sy111" => Some(SY111),
                "TEST_STR_SYMBOL" => Some(TEST_STR_SYMBOL),
                "TEST_INT_SYMBOL" => Some(TEST_INT_SYMBOL),
                "TEST_GROUP_SYMBOL1" => Some(TEST_GROUP_SYMBOL1),
                "TEST_GROUP_SYMBOL2" => Some(TEST_GROUP_SYMBOL2),
                "A" => Some(A),
                "B" => Some(B),
                "C" => Some(C),
                "D" => Some(D),
                "E" => Some(E),
                _ => ceptr_tree::base_defs::base_def_name_to_id(name),
            }
        };

        let mut st = Tree::new();
        let root = parse_semtrex(&mut st, pattern, &resolve)
            .unwrap_or_else(|e| panic!("Failed to parse '{}': {}", pattern, e));
        (st, root)
    }

    // Maps to testMatchTrees (semtrex_spec.h:108)
    #[test]
    fn test_match_trees() {
        let mut dt = Tree::new();
        let data = make_test_tree(&mut dt);

        let mut st = Tree::new();
        let stx = make_test_semtrex(&mut st);

        // Should match
        assert!(matcher::t_match(&st, stx, &dt, data));

        // Add an extra sy99 to the sequence (after sy3), should NOT match
        let mut st2 = Tree::new();
        let stx2 = make_test_semtrex(&mut st2);
        let seq = st2.child(stx2, 2); // SEMTREX_SEQUENCE
        sl(&mut st2, Some(seq), SY99);
        assert!(!matcher::t_match(&st2, stx2, &dt, data));
    }

    // Maps to testMatchOr (semtrex_spec.h:124)
    #[test]
    fn test_match_or() {
        let mut dt = Tree::new();
        let data = make_test_tree(&mut dt);

        // OR: sy1/sy11 | TEST_STR_SYMBOL
        let mut st = Tree::new();
        let or = st.new_root(SEMTREX_OR);
        let s1 = sl(&mut st, Some(or), SY1);
        sl(&mut st, Some(s1), SY11);
        sl(&mut st, Some(or), TEST_STR_SYMBOL);

        // Should match (second branch matches root)
        assert!(matcher::t_match(&st, or, &dt, data));

        // Add an impossible child to the second branch, should not match
        let second = st.child(or, 2);
        sl(&mut st, Some(second), SY99);
        assert!(!matcher::t_match(&st, or, &dt, data));
    }

    // Maps to testMatchAny (semtrex_spec.h:179)
    #[test]
    fn test_match_any() {
        let mut dt = Tree::new();
        let root = dt.new_root(SY0);
        *dt.surface_mut(root) = Surface::String("t".into());
        dt.new_str(root, SY1, "t1");

        // ANY/(sy1)
        let mut st = Tree::new();
        let any = st.new_root(SEMTREX_SYMBOL_ANY);
        let seq = st.new_child(any, SEMTREX_SEQUENCE);
        sl(&mut st, Some(seq), SY1);

        assert!(matcher::t_match(&st, any, &dt, root));

        // Change root symbol - ANY should still match
        dt.morph(root, SY99, Surface::String("t".into()));
        assert!(matcher::t_match(&st, any, &dt, root));
    }

    // Maps to testMatchExcept (semtrex_spec.h:195)
    #[test]
    fn test_match_except() {
        let mut dt = Tree::new();
        let root = dt.new_root(SY0);
        *dt.surface_mut(root) = Surface::String("t".into());
        dt.new_str(root, SY1, "t1");

        // !sy0/(sy1) - should NOT match (sy0 IS the root symbol, so !sy0 fails)
        let mut st = Tree::new();
        let sln_node = sln(&mut st, None, SY0);
        let seq = st.new_child(sln_node, SEMTREX_SEQUENCE);
        sl(&mut st, Some(seq), SY1);
        assert!(!matcher::t_match(&st, sln_node, &dt, root));

        // !sy1/(sy1) - should match (sy0 is NOT sy1)
        let mut st2 = Tree::new();
        let sln_node2 = sln(&mut st2, None, SY1);
        let seq2 = st2.new_child(sln_node2, SEMTREX_SEQUENCE);
        sl(&mut st2, Some(seq2), SY1);
        assert!(matcher::t_match(&st2, sln_node2, &dt, root));

        // !{sy1,sy2} - should match (sy0 is not in set)
        let mut st3 = Tree::new();
        let set_node = sl_set(&mut st3, None, true, &[SY1, SY2]);
        assert!(matcher::t_match(&st3, set_node, &dt, root));

        // !{sy1,sy0} - should NOT match (sy0 IS in set)
        let mut st4 = Tree::new();
        let set_node2 = sl_set(&mut st4, None, true, &[SY1, SY0]);
        assert!(!matcher::t_match(&st4, set_node2, &dt, root));

        // {sy1,sy0} - should match (sy0 IS in set)
        let mut st5 = Tree::new();
        let set_node3 = sl_set(&mut st5, None, false, &[SY1, SY0]);
        assert!(matcher::t_match(&st5, set_node3, &dt, root));

        // {sy1,sy2} - should NOT match (sy0 is NOT in set)
        let mut st6 = Tree::new();
        let set_node4 = sl_set(&mut st6, None, false, &[SY1, SY2]);
        assert!(!matcher::t_match(&st6, set_node4, &dt, root));
    }

    // Maps to testMatchStar (semtrex_spec.h:241) - simplified
    #[test]
    fn test_match_star() {
        // /A/(B*,C)
        let mut st = Tree::new();
        let a = sl(&mut st, None, A);
        let seq = st.new_child(a, SEMTREX_SEQUENCE);
        let star = st.new_child(seq, SEMTREX_ZERO_OR_MORE);
        sl(&mut st, Some(star), B);
        sl(&mut st, Some(seq), C);

        // (A (B) (C)) - should match
        let mut dt = Tree::new();
        let root = dt.new_root(A);
        dt.new_child(root, B);
        dt.new_child(root, C);
        assert!(matcher::t_match(&st, a, &dt, root));

        // (A (B) (B) (B) (C)) - should match
        let mut dt2 = Tree::new();
        let root2 = dt2.new_root(A);
        dt2.new_child(root2, B);
        dt2.new_child(root2, B);
        dt2.new_child(root2, B);
        dt2.new_child(root2, C);
        assert!(matcher::t_match(&st, a, &dt2, root2));

        // /A/(B/C*,D) with nested star
        let mut st2 = Tree::new();
        let a2 = sl(&mut st2, None, A);
        let seq2 = st2.new_child(a2, SEMTREX_SEQUENCE);
        let b = sl(&mut st2, Some(seq2), B);
        let star2 = st2.new_child(b, SEMTREX_ZERO_OR_MORE);
        sl(&mut st2, Some(star2), C);
        sl(&mut st2, Some(seq2), D);

        // (A (B (C)) (D)) - should match
        let mut dt3 = Tree::new();
        let r3 = dt3.new_root(A);
        let b3 = dt3.new_child(r3, B);
        dt3.new_child(b3, C);
        dt3.new_child(r3, D);
        assert!(matcher::t_match(&st2, a2, &dt3, r3));

        // (A (B) (D)) - B with no children, star matches zero - should match
        let mut dt4 = Tree::new();
        let r4 = dt4.new_root(A);
        dt4.new_child(r4, B);
        dt4.new_child(r4, D);
        assert!(matcher::t_match(&st2, a2, &dt4, r4));
    }

    // Maps to testMatchPlus (semtrex_spec.h:309) - simplified
    #[test]
    fn test_match_plus() {
        // /A/(B+,C)
        let mut st = Tree::new();
        let a = sl(&mut st, None, A);
        let seq = st.new_child(a, SEMTREX_SEQUENCE);
        let plus = st.new_child(seq, SEMTREX_ONE_OR_MORE);
        sl(&mut st, Some(plus), B);
        sl(&mut st, Some(seq), C);

        // (A (C)) - no B's, should not match
        let mut dt1 = Tree::new();
        let r1 = dt1.new_root(A);
        dt1.new_child(r1, C);
        assert!(!matcher::t_match(&st, a, &dt1, r1));

        // (A (B) (C)) - one B, should match
        let mut dt2 = Tree::new();
        let r2 = dt2.new_root(A);
        dt2.new_child(r2, B);
        dt2.new_child(r2, C);
        assert!(matcher::t_match(&st, a, &dt2, r2));

        // (A (B) (B) (C)) - two B's, should match
        let mut dt3 = Tree::new();
        let r3 = dt3.new_root(A);
        dt3.new_child(r3, B);
        dt3.new_child(r3, B);
        dt3.new_child(r3, C);
        assert!(matcher::t_match(&st, a, &dt3, r3));
    }

    // Maps to testMatchQ (semtrex_spec.h:341) - simplified
    #[test]
    fn test_match_question() {
        // /A/(B?,C)
        let mut st = Tree::new();
        let a = sl(&mut st, None, A);
        let seq = st.new_child(a, SEMTREX_SEQUENCE);
        let q = st.new_child(seq, SEMTREX_ZERO_OR_ONE);
        sl(&mut st, Some(q), B);
        sl(&mut st, Some(seq), C);

        // (A (C)) - zero B's, should match
        let mut dt1 = Tree::new();
        let r1 = dt1.new_root(A);
        dt1.new_child(r1, C);
        assert!(matcher::t_match(&st, a, &dt1, r1));

        // (A (B) (C)) - one B, should match
        let mut dt2 = Tree::new();
        let r2 = dt2.new_root(A);
        dt2.new_child(r2, B);
        dt2.new_child(r2, C);
        assert!(matcher::t_match(&st, a, &dt2, r2));

        // (A (B) (B) (C)) - two B's, should NOT match (? means 0 or 1)
        let mut dt3 = Tree::new();
        let r3 = dt3.new_root(A);
        dt3.new_child(r3, B);
        dt3.new_child(r3, B);
        dt3.new_child(r3, C);
        assert!(!matcher::t_match(&st, a, &dt3, r3));
    }

    // Maps to testMatchGroup (semtrex_spec.h:380) - simplified
    #[test]
    fn test_match_group() {
        let mut dt = Tree::new();
        let data = make_test_tree(&mut dt);

        // /<TEST_STR_SYMBOL:TEST_STR_SYMBOL>
        let mut st = Tree::new();
        let group = st.new_root(SEMTREX_GROUP);
        *st.surface_mut(group) = Surface::Symbol(TEST_STR_SYMBOL);
        sl(&mut st, Some(group), TEST_STR_SYMBOL);

        let result = matcher::t_matchr(&st, group, &dt, data);
        assert!(result.is_some());
        let r = result.unwrap();
        assert_eq!(r.groups.len(), 1);
        assert!(semeq(r.groups[0].symbol, TEST_STR_SYMBOL));
    }

    // Maps to the group-with-repetition cases in testMatchGroup
    // (semtrex_spec.h:392-473). A capture group whose body contains a
    // repetition must still record the group, its path, and sibling count.
    #[test]
    fn test_match_group_repetition() {
        // /A/(<TEST_GROUP_SYMBOL1:B+>) on (A (B) (B)) — group containing '+'.
        // This case stays hand-built next to its parsed twin so the matcher
        // test does not depend on the parser alone.
        let mut st = Tree::new();
        let a = sl(&mut st, None, A);
        let seq = st.new_child(a, SEMTREX_SEQUENCE);
        let g = st.new_child(seq, SEMTREX_GROUP);
        *st.surface_mut(g) = Surface::Symbol(TEST_GROUP_SYMBOL1);
        let plus = st.new_child(g, SEMTREX_ONE_OR_MORE);
        sl(&mut st, Some(plus), B);

        let (stp, ap) = stx("/A/(<TEST_GROUP_SYMBOL1:B+>)");

        let mut dt = Tree::new();
        let r = dt.new_root(A);
        dt.new_child(r, B);
        dt.new_child(r, B);

        let m = matcher::t_matchr(&st, a, &dt, r).unwrap();
        let mp = matcher::t_matchr(&stp, ap, &dt, r).unwrap();
        assert_eq!(format!("{:?}", m), format!("{:?}", mp));
        assert_eq!(mp.groups.len(), 1);
        assert!(semeq(mp.groups[0].symbol, TEST_GROUP_SYMBOL1));
        assert_eq!(mp.groups[0].path, vec![1]);
        assert_eq!(mp.groups[0].sibling_count, 2);

        // /A/(<TEST_GROUP_SYMBOL1:B*>) on same tree — '*' inside group, n matches
        let (st, a) = stx("/A/(<TEST_GROUP_SYMBOL1:B*>)");

        let m = matcher::t_matchr(&st, a, &dt, r).unwrap();
        assert_eq!(m.groups.len(), 1);
        assert_eq!(m.groups[0].path, vec![1]);
        assert_eq!(m.groups[0].sibling_count, 2);

        // <TEST_GROUP_SYMBOL1:B*> on (A (C)) — zero matching children.
        // The group still opens (child 1 exists) but captures 0 siblings;
        // C reports SEMTREX_MATCH_SIBLINGS_COUNT:0 (semtrex.c __fix).
        let mut dt0 = Tree::new();
        let r0 = dt0.new_root(A);
        dt0.new_child(r0, C);
        let m = matcher::t_matchr(&st, a, &dt0, r0).unwrap();
        assert_eq!(m.groups[0].path, vec![1]);
        assert_eq!(m.groups[0].sibling_count, 0);

        // /A/(<TEST_GROUP_SYMBOL1:.*>) on (A (B) (C) (D)) — '.*' inside group
        let (st, a) = stx("/A/(<TEST_GROUP_SYMBOL1:.*>)");

        let mut dt3 = Tree::new();
        let r3 = dt3.new_root(A);
        dt3.new_child(r3, B);
        dt3.new_child(r3, C);
        dt3.new_child(r3, D);

        let m = matcher::t_matchr(&st, a, &dt3, r3).unwrap();
        assert_eq!(m.groups.len(), 1);
        assert_eq!(m.groups[0].path, vec![1]);
        assert_eq!(m.groups[0].sibling_count, 3);

        // /A/(<TEST_GROUP_SYMBOL1:.+>) — same for '.+'
        let (st, a) = stx("/A/(<TEST_GROUP_SYMBOL1:.+>)");

        let m = matcher::t_matchr(&st, a, &dt3, r3).unwrap();
        assert_eq!(m.groups.len(), 1);
        assert_eq!(m.groups[0].path, vec![1]);
        assert_eq!(m.groups[0].sibling_count, 3);

        // '.+' inside a group on (A) — group open fails on missing node
        let mut dt_empty = Tree::new();
        let re = dt_empty.new_root(A);
        assert!(matcher::t_matchr(&st, a, &dt_empty, re).is_none());
    }

    // A repeated group body followed by more siblings must backtrack to a
    // shorter capture while preserving the group (semtrex_spec.h:435-450).
    #[test]
    fn test_match_group_repetition_then_sibling() {
        // /A/(<TEST_GROUP_SYMBOL1:B+>,C)
        let (st, a) = stx("/A/(<TEST_GROUP_SYMBOL1:B+>,C)");

        // (A (B) (B) (C)) — group captures the two B's, C matches after
        let mut dt = Tree::new();
        let r = dt.new_root(A);
        dt.new_child(r, B);
        dt.new_child(r, B);
        dt.new_child(r, C);

        let m = matcher::t_matchr(&st, a, &dt, r).unwrap();
        assert_eq!(m.groups.len(), 1);
        assert_eq!(m.groups[0].path, vec![1]);
        assert_eq!(m.groups[0].sibling_count, 2);

        // (A (B) (B) (B) (C)) — three B's
        let mut dt2 = Tree::new();
        let r2 = dt2.new_root(A);
        dt2.new_child(r2, B);
        dt2.new_child(r2, B);
        dt2.new_child(r2, B);
        dt2.new_child(r2, C);

        let m = matcher::t_matchr(&st, a, &dt2, r2).unwrap();
        assert_eq!(m.groups[0].sibling_count, 3);

        // (A (B) (C)) — single B
        let mut dt3 = Tree::new();
        let r3 = dt3.new_root(A);
        dt3.new_child(r3, B);
        dt3.new_child(r3, C);

        let m = matcher::t_matchr(&st, a, &dt3, r3).unwrap();
        assert_eq!(m.groups[0].sibling_count, 1);

        // (A (C)) — '+' needs at least one B, no match
        let mut dt4 = Tree::new();
        let r4 = dt4.new_root(A);
        dt4.new_child(r4, C);
        assert!(matcher::t_matchr(&st, a, &dt4, r4).is_none());

        // Repetition outside a group produces no captures at all
        // /A/(B*,C) on (A (B) (B) (C))
        let (st5, a5) = stx("/A/(B*,C)");

        let m = matcher::t_matchr(&st5, a5, &dt, r).unwrap();
        assert_eq!(m.groups.len(), 0);
    }

    // Nested groups where the inner group is inside or contains a
    // repetition (semtrex_spec.h:392-431).
    #[test]
    fn test_match_group_nested_repetition() {
        let mut dt = Tree::new();
        let data = make_test_tree(&mut dt);

        // /TEST_STR_SYMBOL/(<TEST_GROUP_SYMBOL1:.*,<TEST_GROUP_SYMBOL2:.>>,sy4)
        // — repetition inside the outer group, inner group after it
        let (st, s) = stx("/TEST_STR_SYMBOL/(<TEST_GROUP_SYMBOL1:.*,<TEST_GROUP_SYMBOL2:.>>,sy4)");

        let m = matcher::t_matchr(&st, s, &dt, data).unwrap();
        assert_eq!(m.groups.len(), 1);
        let g1 = &m.groups[0];
        assert!(semeq(g1.symbol, TEST_GROUP_SYMBOL1));
        assert_eq!(g1.path, vec![1]);
        assert_eq!(g1.sibling_count, 3);
        assert_eq!(g1.children.len(), 1);
        assert!(semeq(g1.children[0].symbol, TEST_GROUP_SYMBOL2));
        assert_eq!(g1.children[0].path, vec![3]);
        assert_eq!(g1.children[0].sibling_count, 1);

        // /TEST_STR_SYMBOL/(<TEST_GROUP_SYMBOL1:<TEST_GROUP_SYMBOL2:.>*>,sy4)
        // — the inner group itself is repeated; C expects one
        // TEST_GROUP_SYMBOL2 child per iteration (paths /1 /2 /3)
        let (st, s) = stx("/TEST_STR_SYMBOL/(<TEST_GROUP_SYMBOL1:<TEST_GROUP_SYMBOL2:.>*>,sy4)");

        let m = matcher::t_matchr(&st, s, &dt, data).unwrap();
        assert_eq!(m.groups.len(), 1);
        let g1 = &m.groups[0];
        assert_eq!(g1.path, vec![1]);
        assert_eq!(g1.sibling_count, 3);
        assert_eq!(g1.children.len(), 3);
        for (i, child) in g1.children.iter().enumerate() {
            assert!(semeq(child.symbol, TEST_GROUP_SYMBOL2));
            assert_eq!(child.path, vec![(i + 1) as i32]);
            assert_eq!(child.sibling_count, 1);
        }

        // /A/(<TEST_GROUP_SYMBOL1:B/<TEST_GROUP_SYMBOL2:C+>>) on
        // (A (B (C) (C))) — after the inner group closes, the outer group's
        // close sees no node at the deeper cursor [1,3]; C's __fix falls
        // back to the parent child count.
        let (st, a) = stx("/A/(<TEST_GROUP_SYMBOL1:B/<TEST_GROUP_SYMBOL2:C+>>)");

        let mut dt2 = Tree::new();
        let r2 = dt2.new_root(A);
        let b2 = dt2.new_child(r2, B);
        dt2.new_child(b2, C);
        dt2.new_child(b2, C);

        let m = matcher::t_matchr(&st, a, &dt2, r2).unwrap();
        assert_eq!(m.groups.len(), 1);
        let g1 = &m.groups[0];
        assert!(semeq(g1.symbol, TEST_GROUP_SYMBOL1));
        assert_eq!(g1.path, vec![1]);
        assert_eq!(g1.sibling_count, 1);
        assert_eq!(g1.children.len(), 1);
        assert!(semeq(g1.children[0].symbol, TEST_GROUP_SYMBOL2));
        assert_eq!(g1.children[0].path, vec![1, 1]);
        assert_eq!(g1.children[0].sibling_count, 2);

        // /TEST_STR_SYMBOL/(.*,<TEST_GROUP_SYMBOL1:sy3,sy4>) — group
        // includes the final sibling, preceded by a repetition outside
        // the group
        let (st, s) = stx("/TEST_STR_SYMBOL/(.*,<TEST_GROUP_SYMBOL1:sy3,sy4>)");

        let m = matcher::t_matchr(&st, s, &dt, data).unwrap();
        assert_eq!(m.groups.len(), 1);
        assert_eq!(m.groups[0].path, vec![3]);
        assert_eq!(m.groups[0].sibling_count, 2);
    }

    // Maps to testMatchGroupMulti (semtrex_spec.h:475): groups inside an
    // OR inside a '+' each record a separate match child.
    #[test]
    fn test_match_group_multi() {
        // /<TEST_GROUP_SYMBOL1:ASCII_CHARS/((<TEST_GROUP_SYMBOL2:ASCII_CHAR='/'>|<TEST_INT_SYMBOL:ASCII_CHAR='('>)+)>
        // (the original C notation writes the group root as
        // <G1:/ASCII_CHARS/...>; parse_semtrex wants the leading '/' only
        // once, at the start of the pattern)
        let (st, ts) = stx("/<TEST_GROUP_SYMBOL1:ASCII_CHARS/((<TEST_GROUP_SYMBOL2:ASCII_CHAR='/'>|<TEST_INT_SYMBOL:ASCII_CHAR='('>)+)>");

        // data: ASCII_CHARS('/', '(', '(')
        let mut dt = Tree::new();
        let s = dt.new_root(ASCII_CHARS);
        dt.new_char(s, ASCII_CHAR, b'/');
        dt.new_char(s, ASCII_CHAR, b'(');
        dt.new_char(s, ASCII_CHAR, b'(');

        let m = matcher::t_matchr(&st, ts, &dt, s).unwrap();
        assert_eq!(m.groups.len(), 1);
        let top = &m.groups[0];
        assert!(semeq(top.symbol, TEST_GROUP_SYMBOL1));
        assert_eq!(top.path, Vec::<i32>::new());
        assert_eq!(top.sibling_count, 1);
        assert_eq!(top.children.len(), 3);
        assert!(semeq(top.children[0].symbol, TEST_GROUP_SYMBOL2));
        assert_eq!(top.children[0].path, vec![1]);
        assert_eq!(top.children[0].sibling_count, 1);
        assert!(semeq(top.children[1].symbol, TEST_INT_SYMBOL));
        assert_eq!(top.children[1].path, vec![2]);
        assert!(semeq(top.children[2].symbol, TEST_INT_SYMBOL));
        assert_eq!(top.children[2].path, vec![3]);
    }

    // Maps to testMatchLiteralValue (semtrex_spec.h:520)
    #[test]
    fn test_match_value() {
        let mut dt = Tree::new();
        let data = make_test_tree(&mut dt);

        // VALUE_LITERAL_NOT: should not match when value IS equal
        let mut st = Tree::new();
        let vl = st.new_root(SEMTREX_VALUE_LITERAL_NOT);
        st.new_str(vl, TEST_STR_SYMBOL, "t");
        assert!(!matcher::t_match(&st, vl, &dt, data));

        // VALUE_LITERAL: should match when value equals
        let mut st2 = Tree::new();
        let vl2 = st2.new_root(SEMTREX_VALUE_LITERAL);
        st2.new_str(vl2, TEST_STR_SYMBOL, "t");
        assert!(matcher::t_match(&st2, vl2, &dt, data));

        // Wrong symbol: should not match
        let mut st3 = Tree::new();
        let vl3 = st3.new_root(SEMTREX_VALUE_LITERAL);
        st3.new_str(vl3, TEST_INT_SYMBOL, "t");
        assert!(!matcher::t_match(&st3, vl3, &dt, data));

        // Wrong value: should not match
        let mut st4 = Tree::new();
        let vl4 = st4.new_root(SEMTREX_VALUE_LITERAL);
        st4.new_str(vl4, TEST_STR_SYMBOL, "x");
        assert!(!matcher::t_match(&st4, vl4, &dt, data));

        // Value set: {"t","q"} should match (t is in set)
        let mut st5 = Tree::new();
        let vl5 = st5.new_root(SEMTREX_VALUE_LITERAL);
        let set5 = st5.new_child(vl5, SEMTREX_VALUE_SET);
        st5.new_str(set5, TEST_STR_SYMBOL, "t");
        st5.new_str(set5, TEST_STR_SYMBOL, "q");
        assert!(matcher::t_match(&st5, vl5, &dt, data));

        // Value set: {"q","x"} should NOT match
        let mut st6 = Tree::new();
        let vl6 = st6.new_root(SEMTREX_VALUE_LITERAL);
        let set6 = st6.new_child(vl6, SEMTREX_VALUE_SET);
        st6.new_str(set6, TEST_STR_SYMBOL, "q");
        st6.new_str(set6, TEST_STR_SYMBOL, "x");
        assert!(!matcher::t_match(&st6, vl6, &dt, data));

        // NOT value set: !{"q","x"} should match (t not in set)
        let mut st7 = Tree::new();
        let vl7 = st7.new_root(SEMTREX_VALUE_LITERAL_NOT);
        let set7 = st7.new_child(vl7, SEMTREX_VALUE_SET);
        st7.new_str(set7, TEST_STR_SYMBOL, "q");
        st7.new_str(set7, TEST_STR_SYMBOL, "x");
        assert!(matcher::t_match(&st7, vl7, &dt, data));

        // NOT value set: !{"q","t"} should NOT match (t IS in set)
        let mut st8 = Tree::new();
        let vl8 = st8.new_root(SEMTREX_VALUE_LITERAL_NOT);
        let set8 = st8.new_child(vl8, SEMTREX_VALUE_SET);
        st8.new_str(set8, TEST_STR_SYMBOL, "q");
        st8.new_str(set8, TEST_STR_SYMBOL, "t");
        assert!(!matcher::t_match(&st8, vl8, &dt, data));
    }

    // Maps to testMatchDescend (semtrex_spec.h:592)
    #[test]
    fn test_match_descend() {
        let mut dt = Tree::new();
        let data = make_test_tree(&mut dt);

        // //sy1 - descend and match sy1 (should match, sy1 is first child)
        let mut st = Tree::new();
        let desc = st.new_root(SEMTREX_DESCEND);
        sl(&mut st, Some(desc), SY1);
        assert!(matcher::t_match(&st, desc, &dt, data));

        // //sy11 - should NOT match (sy11 is grandchild, not child)
        let mut st2 = Tree::new();
        let desc2 = st2.new_root(SEMTREX_DESCEND);
        sl(&mut st2, Some(desc2), SY11);
        assert!(!matcher::t_match(&st2, desc2, &dt, data));

        // ///sy11 - double descend should match
        let mut st3 = Tree::new();
        let desc3 = st3.new_root(SEMTREX_DESCEND);
        let desc3b = st3.new_child(desc3, SEMTREX_DESCEND);
        sl(&mut st3, Some(desc3b), SY11);
        assert!(matcher::t_match(&st3, desc3, &dt, data));
    }

    // Maps to testMatchWalk (semtrex_spec.h:618)
    #[test]
    fn test_match_walk() {
        let mut dt = Tree::new();
        let data = make_test_tree(&mut dt);

        // %sy111 - walk to find sy111 deep in tree
        let mut st = Tree::new();
        let walk = st.new_root(SEMTREX_WALK);
        sl(&mut st, Some(walk), SY111);
        assert!(matcher::t_match(&st, walk, &dt, data));

        // %TEST_INT_SYMBOL - should not find (doesn't exist)
        let mut st2 = Tree::new();
        let walk2 = st2.new_root(SEMTREX_WALK);
        sl(&mut st2, Some(walk2), TEST_INT_SYMBOL);
        assert!(!matcher::t_match(&st2, walk2, &dt, data));

        // %sy22 - walk to find sy22 in right branch
        let mut st3 = Tree::new();
        let walk3 = st3.new_root(SEMTREX_WALK);
        sl(&mut st3, Some(walk3), SY22);
        assert!(matcher::t_match(&st3, walk3, &dt, data));

        // %(sy3,sy4) - walk to find sequence
        let mut st4 = Tree::new();
        let walk4 = st4.new_root(SEMTREX_WALK);
        let group4 = st4.new_child(walk4, SEMTREX_GROUP);
        *st4.surface_mut(group4) = Surface::Symbol(TEST_GROUP_SYMBOL1);
        let seq4 = st4.new_child(group4, SEMTREX_SEQUENCE);
        sl(&mut st4, Some(seq4), SY3);
        sl(&mut st4, Some(seq4), SY4);
        let result = matcher::t_matchr(&st4, walk4, &dt, data);
        assert!(result.is_some());
        let r = result.unwrap();
        assert_eq!(r.groups.len(), 1);
        assert_eq!(r.groups[0].path, vec![3]); // sy3 is child 3
        assert_eq!(r.groups[0].sibling_count, 2);
    }

    // Maps to testMatchNot (semtrex_spec.h:671)
    #[test]
    fn test_match_not() {
        let mut dt = Tree::new();
        let data = make_test_tree(&mut dt);

        // /TEST_STR_SYMBOL/~sy2 - first child is NOT sy2 (it's sy1), should match
        let mut st = Tree::new();
        let root_sl = sl(&mut st, None, TEST_STR_SYMBOL);
        let not = st.new_child(root_sl, SEMTREX_NOT);
        sl(&mut st, Some(not), SY2);
        assert!(matcher::t_match(&st, root_sl, &dt, data));

        // /TEST_STR_SYMBOL/~sy1 - first child IS sy1, should NOT match
        let mut st2 = Tree::new();
        let root_sl2 = sl(&mut st2, None, TEST_STR_SYMBOL);
        let not2 = st2.new_child(root_sl2, SEMTREX_NOT);
        sl(&mut st2, Some(not2), SY1);
        assert!(!matcher::t_match(&st2, root_sl2, &dt, data));
    }

    // Test basic value matching with char surfaces
    #[test]
    fn test_match_char_value() {
        let mut dt = Tree::new();
        let root = dt.new_root(ASCII_CHARS);
        dt.new_char(root, ASCII_CHAR, b'/');
        dt.new_char(root, ASCII_CHAR, b'a');
        dt.new_char(root, ASCII_CHAR, b'b');

        // /ASCII_CHARS/(ASCII_CHAR='/',.)
        let mut st = Tree::new();
        let chars = sl(&mut st, None, ASCII_CHARS);
        let seq = st.new_child(chars, SEMTREX_SEQUENCE);

        let vl = st.new_child(seq, SEMTREX_VALUE_LITERAL);
        st.new_char(vl, ASCII_CHAR, b'/');

        st.new_child(seq, SEMTREX_SYMBOL_ANY);

        assert!(matcher::t_match(&st, chars, &dt, root));
    }

    // Test OR with child patterns (from testMatchOr extended cases)
    #[test]
    fn test_match_or_with_children() {
        // /A/(B|C/D,E)
        let mut st = Tree::new();
        let a = sl(&mut st, None, A);
        let seq = st.new_child(a, SEMTREX_SEQUENCE);
        let or = st.new_child(seq, SEMTREX_OR);
        sl(&mut st, Some(or), B);
        let c = sl(&mut st, Some(or), C);
        sl(&mut st, Some(c), D);
        sl(&mut st, Some(seq), E);

        // (A (C (D)) (E)) should match second OR branch
        let mut dt1 = Tree::new();
        let r1 = dt1.new_root(A);
        let c1 = dt1.new_child(r1, C);
        dt1.new_child(c1, D);
        dt1.new_child(r1, E);
        assert!(matcher::t_match(&st, a, &dt1, r1));

        // (A (B) (E)) should match first OR branch
        let mut dt2 = Tree::new();
        let r2 = dt2.new_root(A);
        dt2.new_child(r2, B);
        dt2.new_child(r2, E);
        assert!(matcher::t_match(&st, a, &dt2, r2));

        // (A (C) (E)) - C without D child, should NOT match
        let mut dt3 = Tree::new();
        let r3 = dt3.new_root(A);
        dt3.new_child(r3, C);
        dt3.new_child(r3, E);
        assert!(!matcher::t_match(&st, a, &dt3, r3));
    }

    /// Simple name function for test symbols
    fn test_name(sid: SemanticID) -> String {
        // Check base_defs first
        if let Some(name) = ceptr_tree::base_defs::base_def_name(sid) {
            return name.to_string();
        }
        // Test symbols
        match (sid.context, sid.semtype, sid.id) {
            (0, 0, 0) => "sy0".into(),
            (0, 0, 1) => "sy1".into(),
            (0, 0, 2) => "sy2".into(),
            (0, 0, 3) => "sy3".into(),
            (0, 0, 4) => "sy4".into(),
            (0, 0, 11) => "sy11".into(),
            (0, 0, 21) => "sy21".into(),
            (0, 0, 22) => "sy22".into(),
            (0, 0, 99) => "sy99".into(),
            (0, 0, 111) => "sy111".into(),
            (99, SEM_TYPE_SYMBOL, 1) => "TEST_STR_SYMBOL".into(),
            (99, SEM_TYPE_SYMBOL, 2) => "TEST_INT_SYMBOL".into(),
            (99, SEM_TYPE_SYMBOL, 50) => "TEST_GROUP_SYMBOL1".into(),
            (99, SEM_TYPE_SYMBOL, 51) => "TEST_GROUP_SYMBOL2".into(),
            (99, SEM_TYPE_SYMBOL, 100) => "A".into(),
            (99, SEM_TYPE_SYMBOL, 101) => "B".into(),
            (99, SEM_TYPE_SYMBOL, 102) => "C".into(),
            (99, SEM_TYPE_SYMBOL, 103) => "D".into(),
            (99, SEM_TYPE_SYMBOL, 104) => "E".into(),
            _ => format!("{}.{}.{}", sid.context, sid.semtype, sid.id),
        }
    }

    // Maps to testSemtrexDump (semtrex_spec.h:742)
    #[test]
    fn test_semtrex_dump() {
        use crate::parser::dump_semtrex;

        // /TEST_STR_SYMBOL/(sy1/sy11/sy111,sy2,sy3)
        let mut st = Tree::new();
        let stx = make_test_semtrex(&mut st);
        assert_eq!(
            dump_semtrex(&st, stx, &test_name),
            "/TEST_STR_SYMBOL/(sy1/sy11/sy111,sy2,sy3)"
        );

        // /TEST_STR_SYMBOL/(<TEST_GROUP_SYMBOL1:.*,<TEST_GROUP_SYMBOL2:.>>,sy4)
        let mut st2 = Tree::new();
        let s = sl(&mut st2, None, TEST_STR_SYMBOL);
        let seq = st2.new_child(s, SEMTREX_SEQUENCE);
        let sg = st2.new_child(seq, SEMTREX_GROUP);
        *st2.surface_mut(sg) = Surface::Symbol(TEST_GROUP_SYMBOL1);
        let sg_seq = st2.new_child(sg, SEMTREX_SEQUENCE);
        let star = st2.new_child(sg_seq, SEMTREX_ZERO_OR_MORE);
        st2.new_child(star, SEMTREX_SYMBOL_ANY);
        let sg2 = st2.new_child(sg_seq, SEMTREX_GROUP);
        *st2.surface_mut(sg2) = Surface::Symbol(TEST_GROUP_SYMBOL2);
        st2.new_child(sg2, SEMTREX_SYMBOL_ANY);
        sl(&mut st2, Some(seq), SY4);
        assert_eq!(
            dump_semtrex(&st2, s, &test_name),
            "/TEST_STR_SYMBOL/(<TEST_GROUP_SYMBOL1:.*,<TEST_GROUP_SYMBOL2:.>>,sy4)"
        );

        // /TEST_STR_SYMBOL|TEST_INT_SYMBOL
        let mut st3 = Tree::new();
        let or = st3.new_root(SEMTREX_OR);
        sl(&mut st3, Some(or), TEST_STR_SYMBOL);
        sl(&mut st3, Some(or), TEST_INT_SYMBOL);
        assert_eq!(
            dump_semtrex(&st3, or, &test_name),
            "/TEST_STR_SYMBOL|TEST_INT_SYMBOL"
        );

        // /ASCII_CHAR!='x'
        let mut st4 = Tree::new();
        let vl = st4.new_root(SEMTREX_VALUE_LITERAL_NOT);
        st4.new_char(vl, ASCII_CHAR, b'x');
        assert_eq!(
            dump_semtrex(&st4, vl, &test_name),
            "/ASCII_CHAR!='x'"
        );

        // /ASCII_CHAR='x'
        let mut st5 = Tree::new();
        let vl2 = st5.new_root(SEMTREX_VALUE_LITERAL);
        st5.new_char(vl2, ASCII_CHAR, b'x');
        assert_eq!(
            dump_semtrex(&st5, vl2, &test_name),
            "/ASCII_CHAR='x'"
        );

        // /TEST_STR_SYMBOL="test"
        let mut st6 = Tree::new();
        let vl3 = st6.new_root(SEMTREX_VALUE_LITERAL);
        st6.new_str(vl3, TEST_STR_SYMBOL, "test");
        assert_eq!(
            dump_semtrex(&st6, vl3, &test_name),
            "/TEST_STR_SYMBOL=\"test\""
        );

        // /TEST_INT_SYMBOL=314
        let mut st7 = Tree::new();
        let vl4 = st7.new_root(SEMTREX_VALUE_LITERAL);
        st7.new_int(vl4, TEST_INT_SYMBOL, 314);
        assert_eq!(
            dump_semtrex(&st7, vl4, &test_name),
            "/TEST_INT_SYMBOL=314"
        );

        // /TEST_STR_SYMBOL/~sy1
        let mut st8 = Tree::new();
        let s8 = sl(&mut st8, None, TEST_STR_SYMBOL);
        let not = st8.new_child(s8, SEMTREX_NOT);
        sl(&mut st8, Some(not), SY1);
        assert_eq!(
            dump_semtrex(&st8, s8, &test_name),
            "/TEST_STR_SYMBOL/~sy1"
        );
    }

    // Maps to testSemtrexParse (semtrex_spec.h:794)
    #[test]
    fn test_semtrex_parse() {
        use crate::parser::{dump_semtrex, parse_semtrex};

        let resolve = |name: &str| -> Option<SemanticID> {
            // Check test symbols first
            match name {
                "sy0" => Some(SY0),
                "sy1" => Some(SY1),
                "sy2" => Some(SY2),
                "sy3" => Some(SY3),
                "sy4" => Some(SY4),
                "sy11" => Some(SY11),
                "sy21" => Some(SY21),
                "sy22" => Some(SY22),
                "sy99" => Some(SY99),
                "sy111" => Some(SY111),
                "TEST_STR_SYMBOL" => Some(TEST_STR_SYMBOL),
                "TEST_INT_SYMBOL" => Some(TEST_INT_SYMBOL),
                "TEST_GROUP_SYMBOL1" => Some(TEST_GROUP_SYMBOL1),
                "TEST_GROUP_SYMBOL2" => Some(TEST_GROUP_SYMBOL2),
                "A" => Some(A),
                "B" => Some(B),
                "C" => Some(C),
                "D" => Some(D),
                "E" => Some(E),
                _ => {
                    // Try base_defs by name
                    ceptr_tree::base_defs::base_def_name_to_id(name)
                }
            }
        };

        // Structural round-trip: parse → dump → parse → dump should stabilize
        let stable_trip = |stx: &str| {
            let mut t1 = Tree::new();
            let r1 = parse_semtrex(&mut t1, stx, &resolve)
                .unwrap_or_else(|e| panic!("Failed to parse '{}': {}", stx, e));
            let d1 = dump_semtrex(&t1, r1, &test_name);
            let mut t2 = Tree::new();
            let r2 = parse_semtrex(&mut t2, &d1, &resolve)
                .unwrap_or_else(|e| panic!("Failed to re-parse '{}': {}", d1, e));
            let d2 = dump_semtrex(&t2, r2, &test_name);
            assert_eq!(d1, d2, "Structural round-trip unstable for: {} → {}", stx, d1);
        };

        // Exact round-trip for simple cases
        let exact_trip = |stx: &str| {
            let mut t = Tree::new();
            let root = parse_semtrex(&mut t, stx, &resolve)
                .unwrap_or_else(|e| panic!("Failed to parse '{}': {}", stx, e));
            let dumped = dump_semtrex(&t, root, &test_name);
            assert_eq!(dumped, stx, "Exact round-trip failed for: {}", stx);
        };

        // Basic symbol literal with children
        exact_trip("/TEST_STR_SYMBOL/(sy1/sy11/sy111,sy2,sy3)");

        // Quantifiers with ANY
        exact_trip("/TEST_STR_SYMBOL/(.+,sy1,.*,sy2,.?)");

        // Walk with groups and sequences (parens optional around walk)
        stable_trip("/STX_TOKENS/(%<SEMTREX_SEQUENCE:(!STX_COMMA,STX_COMMA)+,!STX_COMMA>)");

        // Nested slash children
        exact_trip("/HTTP_REQUEST/(.,.,HTTP_REQUEST_PATH/HTTP_REQUEST_PATH_SEGMENTS/<HTTP_REQUEST_PATH_SEGMENT:HTTP_REQUEST_PATH_SEGMENT>)");

        // Value literals: int, char, string, not-string
        exact_trip("/TEST_STR_SYMBOL/(TEST_INT_SYMBOL=314,ASCII_CHAR='x',TEST_STR_SYMBOL=\"abc\",TEST_STR_SYMBOL!=\"abc\")");

        // Not operator
        exact_trip("/TEST_STR_SYMBOL/~sy2");

        // Groups with quantifiers and negation
        exact_trip("/STX_TOKENS/(.*,<STX_OP:STX_OP,<STX_SIBS:!STX_CP+>,STX_CP>)");

        // Value literal at root level
        exact_trip("/TEST_STR_SYMBOL=\"fish\"");

        // Value sets
        exact_trip("/ASCII_CHARS/(ASCII_CHAR={'a','b'},ASCII_CHAR!={'a','b'})");

        // Symbol sets
        exact_trip("/STX_TOKENS/(!{STX_OP,STX_CP},ASCII_CHAR!={'a','b'},{STX_OP,STX_CP})");

        // Symbol with quantifier child
        exact_trip("/HTTP_REQUEST/(HTTP_REQUEST_HEADERS/HTTP_REQUEST_HOST*,HTTP_REQUEST_BODY)");
    }

    // Test that parsed semtrex actually matches correctly
    #[test]
    fn test_semtrex_parse_and_match() {
        use crate::parser::parse_semtrex;

        let resolve = |name: &str| -> Option<SemanticID> {
            match name {
                "A" => Some(A),
                "B" => Some(B),
                "C" => Some(C),
                "D" => Some(D),
                "E" => Some(E),
                "TEST_STR_SYMBOL" => Some(TEST_STR_SYMBOL),
                "TEST_INT_SYMBOL" => Some(TEST_INT_SYMBOL),
                "sy1" => Some(SY1),
                "sy2" => Some(SY2),
                "sy3" => Some(SY3),
                "sy4" => Some(SY4),
                "sy11" => Some(SY11),
                "sy111" => Some(SY111),
                _ => ceptr_tree::base_defs::base_def_name_to_id(name),
            }
        };

        // Parse /A/(B*,C) and test matching
        let mut st = Tree::new();
        let stx = parse_semtrex(&mut st, "/A/(B*,C)", &resolve).unwrap();

        // (A (B) (B) (C)) should match
        let mut dt = Tree::new();
        let r = dt.new_root(A);
        dt.new_child(r, B);
        dt.new_child(r, B);
        dt.new_child(r, C);
        assert!(matcher::t_match(&st, stx, &dt, r));

        // (A (C)) should match (zero B's)
        let mut dt2 = Tree::new();
        let r2 = dt2.new_root(A);
        dt2.new_child(r2, C);
        assert!(matcher::t_match(&st, stx, &dt2, r2));

        // Parse /TEST_STR_SYMBOL/(sy1/sy11/sy111,sy2,sy3) and match test tree
        let mut st2 = Tree::new();
        let stx2 = parse_semtrex(&mut st2, "/TEST_STR_SYMBOL/(sy1/sy11/sy111,sy2,sy3)", &resolve).unwrap();
        let mut dt3 = Tree::new();
        let data = make_test_tree(&mut dt3);
        assert!(matcher::t_match(&st2, stx2, &dt3, data));
    }

    // Test OR precedence: A|B|C parses as (A|B)|C (left-associative)
    #[test]
    fn test_semtrex_parse_or_precedence() {
        use crate::parser::{dump_semtrex, parse_semtrex};

        let resolve = |name: &str| -> Option<SemanticID> {
            match name {
                _ => ceptr_tree::base_defs::base_def_name_to_id(name),
            }
        };

        let mut t = Tree::new();
        let root = parse_semtrex(&mut t, "/STX_STAR|STX_PLUS|STX_Q", &resolve).unwrap();
        // C produces: (STX_STAR|STX_PLUS)|STX_Q
        assert_eq!(dump_semtrex(&t, root, &test_name), "/(STX_STAR|STX_PLUS)|STX_Q");
    }

    // Test dump of star/plus patterns
    #[test]
    fn test_semtrex_dump_quantifiers() {
        use crate::parser::dump_semtrex;

        // /A/(B*,C)
        let mut st = Tree::new();
        let a = sl(&mut st, None, A);
        let seq = st.new_child(a, SEMTREX_SEQUENCE);
        let star = st.new_child(seq, SEMTREX_ZERO_OR_MORE);
        sl(&mut st, Some(star), B);
        sl(&mut st, Some(seq), C);
        assert_eq!(dump_semtrex(&st, a, &test_name), "/A/(B*,C)");

        // /A/(B/C*,D)
        let mut st2 = Tree::new();
        let a2 = sl(&mut st2, None, A);
        let seq2 = st2.new_child(a2, SEMTREX_SEQUENCE);
        let b = sl(&mut st2, Some(seq2), B);
        let star2 = st2.new_child(b, SEMTREX_ZERO_OR_MORE);
        sl(&mut st2, Some(star2), C);
        sl(&mut st2, Some(seq2), D);
        assert_eq!(dump_semtrex(&st2, a2, &test_name), "/A/(B/C*,D)");
    }

    // Maps to testSemtrexReplace (semtrex_spec.h:963)
    #[test]
    fn test_semtrex_replace() {
        use crate::replace;

        // Build semtrex: %EXPECT/(.*,<ACTION:GOAL=some_process>)
        // Simplified: walk to find an EXPECT node whose children include
        // a GOAL child matching some_process, and capture it as ACTION group
        let expect_sym = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 200 };
        let pattern_sym = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 201 };
        let goal_sym = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 202 };
        let action_sym = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 203 };
        let respond_sym = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 204 };
        let interaction_sym = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 205 };
        let some_process = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 206 };

        // Build semtrex: %EXPECT/(.*,<ACTION:GOAL=some_process>)
        let mut stx = Tree::new();
        let walk = stx.new_root(SEMTREX_WALK);
        let expect_lit = stx.new_child(walk, SEMTREX_SYMBOL_LITERAL);
        stx.new_symbol(expect_lit, SEMTREX_SYMBOL, expect_sym);
        let seq = stx.new_child(expect_lit, SEMTREX_SEQUENCE);
        let star = stx.new_child(seq, SEMTREX_ZERO_OR_MORE);
        stx.new_child(star, SEMTREX_SYMBOL_ANY);
        let group = stx.new_child(seq, SEMTREX_GROUP);
        *stx.surface_mut(group) = Surface::Symbol(action_sym);
        let vl = stx.new_child(group, SEMTREX_VALUE_LITERAL);
        stx.new_symbol(vl, goal_sym, some_process);

        // Build data tree: interaction(EXPECT(PATTERN, GOAL=some_process))
        let mut dt = Tree::new();
        let inter = dt.new_root(interaction_sym);
        let expect = dt.new_child(inter, expect_sym);
        dt.new_child(expect, pattern_sym);
        dt.new_symbol(expect, goal_sym, some_process);

        // Replace: change matched ACTION group to RESPOND
        replace::stx_replace(
            &stx, walk, &mut dt, inter,
            action_sym, action_sym, Surface::Symbol(respond_sym),
        );

        // Verify: GOAL node should now be ACTION with RESPOND surface
        let expect_node = dt.child(inter, 1);
        assert_eq!(dt.children(expect_node), 2);
        let action_node = dt.child(expect_node, 2);
        assert!(semeq(dt.symbol(action_node), action_sym));
        if let Surface::Symbol(s) = dt.surface(action_node) {
            assert!(semeq(*s, respond_sym));
        } else {
            panic!("Expected Symbol surface on replaced node");
        }
    }

    // Maps to __stx_dump_state / _stx_dump (semtrex_spec.h:719)
    #[test]
    fn test_fsa_dump() {
        use crate::fsa::Fsa;

        // Simple: /A
        let mut st = Tree::new();
        let a = sl(&mut st, None, A);
        let fsa = Fsa::compile(&st, a).unwrap();
        let dump = fsa.dump();
        // Should contain the A symbol and match state
        assert!(dump.contains("(99."), "dump should contain symbol ID: {}", dump);
        assert!(dump.contains("(M)"), "dump should end with match state: {}", dump);

        // /A/(B,C) — sequence with children
        let mut st2 = Tree::new();
        let a2 = sl(&mut st2, None, A);
        let seq2 = st2.new_child(a2, SEMTREX_SEQUENCE);
        sl(&mut st2, Some(seq2), B);
        sl(&mut st2, Some(seq2), C);
        let fsa2 = Fsa::compile(&st2, a2).unwrap();
        let dump2 = fsa2.dump();
        assert!(dump2.contains("(M)"), "dump should contain match: {}", dump2);

        // /A|B — alternation should produce Split state
        let mut st3 = Tree::new();
        let or = st3.new_root(SEMTREX_OR);
        sl(&mut st3, Some(or), A);
        sl(&mut st3, Some(or), B);
        let fsa3 = Fsa::compile(&st3, or).unwrap();
        let dump3 = fsa3.dump();
        assert!(dump3.contains("(S)"), "alternation dump should contain Split: {}", dump3);

        // Individual state dump
        let state_str = fsa.dump_state(fsa.match_state);
        assert_eq!(state_str, "(M)");
    }

    // Test embody_from_match
    #[test]
    fn test_embody_from_match() {
        use crate::replace;

        let mut dt = Tree::new();
        let data = make_test_tree(&mut dt);

        // Match with group capturing sy3,sy4
        let mut st = Tree::new();
        let walk = st.new_root(SEMTREX_WALK);
        let group = st.new_child(walk, SEMTREX_GROUP);
        *st.surface_mut(group) = Surface::Symbol(TEST_GROUP_SYMBOL1);
        let seq = st.new_child(group, SEMTREX_SEQUENCE);
        sl(&mut st, Some(seq), SY3);
        sl(&mut st, Some(seq), SY4);

        let result = matcher::t_matchr(&st, walk, &dt, data).unwrap();
        assert_eq!(result.groups.len(), 1);

        // Embody: create new tree from match
        let mut dest = Tree::new();
        let embodied = replace::embody_from_match(&dt, data, &result.groups[0], &mut dest);
        assert!(embodied.is_some());
        let root = embodied.unwrap();
        assert!(semeq(dest.symbol(root), TEST_GROUP_SYMBOL1));
        // Should have cloned the matched siblings
        assert!(dest.children(root) >= 1);
    }

    /// S22: stx_replace_subtree replaces matched node with full subtree.
    ///
    /// Maps from semtrex.c:829 — `_stx_replace` with `_t_clone(replace)`.
    #[test]
    fn test_stx_replace_subtree() {
        use crate::replace;

        let target_sym = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 200 };
        let wrapper_sym = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 201 };
        let replacement_sym = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 202 };
        let child_sym = SemanticID { context: 99, semtype: SEM_TYPE_SYMBOL, id: 203 };

        // Build semtrex: %<GROUP:TARGET>  (walk to find TARGET, capture as GROUP)
        let mut stx = Tree::new();
        let walk = stx.new_root(SEMTREX_WALK);
        let group = stx.new_child(walk, SEMTREX_GROUP);
        *stx.surface_mut(group) = Surface::Symbol(target_sym);
        sl(&mut stx, Some(group), target_sym);

        // Build data tree: WRAPPER(TARGET("old"), B)
        let mut dt = Tree::new();
        let root = dt.new_root(wrapper_sym);
        let target = dt.new_str(root, target_sym, "old");
        dt.new_child(target, B);  // child of old target
        dt.new_child(root, B);

        // Build replacement subtree: REPLACEMENT("new")(CHILD_SYM("c1"), CHILD_SYM("c2"))
        let repl = dt.new_root(replacement_sym);
        *dt.surface_mut(repl) = Surface::String("new".into());
        dt.new_str(repl, child_sym, "c1");
        dt.new_str(repl, child_sym, "c2");

        // Replace: TARGET node → clone of replacement subtree
        replace::stx_replace_subtree(&stx, walk, &mut dt, root, target_sym, repl);

        // The first child of root should now be replacement_sym with 2 children
        let replaced = dt.child(root, 1);
        assert!(semeq(dt.symbol(replaced), replacement_sym));
        assert_eq!(dt.children(replaced), 2);
        if let Surface::String(s) = dt.surface(replaced) {
            assert_eq!(s, "new");
        } else {
            panic!("Expected String surface on replaced node");
        }
        // Children should be child_sym
        assert!(semeq(dt.symbol(dt.child(replaced, 1)), child_sym));
        assert!(semeq(dt.symbol(dt.child(replaced, 2)), child_sym));
        // Second child of root (B) should be unchanged
        assert!(semeq(dt.symbol(dt.child(root, 2)), B));
    }

    /// M3: results_to_sem_map builds SEMANTIC_MAP from match results.
    ///
    /// Maps from `_stx_results2sem_map` (semtrex.c:2029).
    #[test]
    fn test_results_to_sem_map_structure() {
        use crate::replace;

        // Build data tree: (A (B "hello") (C "world"))
        let mut dt = Tree::new();
        let root = dt.new_root(A);
        dt.new_str(root, B, "hello");
        dt.new_str(root, C, "world");

        // Build semtrex: /A/(<GRP1:B>,<GRP2:C>)
        let mut st = Tree::new();
        let a = sl(&mut st, None, A);
        let seq = st.new_child(a, SEMTREX_SEQUENCE);
        let g1 = st.new_child(seq, SEMTREX_GROUP);
        *st.surface_mut(g1) = Surface::Symbol(TEST_GROUP_SYMBOL1);
        sl(&mut st, Some(g1), B);
        let g2 = st.new_child(seq, SEMTREX_GROUP);
        *st.surface_mut(g2) = Surface::Symbol(TEST_GROUP_SYMBOL2);
        sl(&mut st, Some(g2), C);

        let result = matcher::t_matchr(&st, a, &dt, root).unwrap();
        assert_eq!(result.groups.len(), 2);

        // Build SEMANTIC_MAP
        let sem_map = replace::results_to_sem_map(&mut dt, root, &result);

        // Should be: (SEMANTIC_MAP
        //   (SEMANTIC_LINK (USAGE:TEST_GROUP_SYMBOL1) (REPLACEMENT_VALUE (B "hello")))
        //   (SEMANTIC_LINK (USAGE:TEST_GROUP_SYMBOL2) (REPLACEMENT_VALUE (C "world"))))
        assert!(semeq(dt.symbol(sem_map), SEMANTIC_MAP));
        assert_eq!(dt.children(sem_map), 2);

        let link1 = dt.child(sem_map, 1);
        assert!(semeq(dt.symbol(link1), SEMANTIC_LINK));
        let usage1 = dt.child(link1, 1);
        assert!(semeq(dt.symbol(usage1), USAGE));
        assert!(semeq(dt.surface(usage1).as_symbol(), TEST_GROUP_SYMBOL1));
        let repl1 = dt.child(link1, 2);
        assert!(semeq(dt.symbol(repl1), REPLACEMENT_VALUE));
        assert_eq!(dt.children(repl1), 1);
        let val1 = dt.child(repl1, 1);
        assert!(semeq(dt.symbol(val1), B));
        assert_eq!(dt.surface(val1).as_str(), "hello");

        let link2 = dt.child(sem_map, 2);
        let repl2 = dt.child(link2, 2);
        let val2 = dt.child(repl2, 1);
        assert!(semeq(dt.symbol(val2), C));
        assert_eq!(dt.surface(val2).as_str(), "world");
    }

    /// S23: NOT with groups and walk inside should still match correctly.
    ///
    /// Tests that try_inner_match handles GroupOpen, GroupClose, Walk,
    /// and Descend states when evaluating NOT branches.
    #[test]
    fn test_semtrex_not_with_walk_and_group() {
        // Test 1: /A/~B should match (A (C)) since first child is NOT B
        let mut st = Tree::new();
        let a = sl(&mut st, None, A);
        let not = st.new_child(a, SEMTREX_NOT);
        sl(&mut st, Some(not), B);

        let mut dt = Tree::new();
        let r = dt.new_root(A);
        dt.new_child(r, C);
        assert!(matcher::t_match(&st, a, &dt, r));

        // Test 2: /A/~B should NOT match (A (B)) since first child IS B
        let mut dt2 = Tree::new();
        let r2 = dt2.new_root(A);
        dt2.new_child(r2, B);
        assert!(!matcher::t_match(&st, a, &dt2, r2));

        // Test 3: /A/(~B,C) — NOT in sequence: first child NOT B, second is C
        let mut st3 = Tree::new();
        let a3 = sl(&mut st3, None, A);
        let seq3 = st3.new_child(a3, SEMTREX_SEQUENCE);
        let not3 = st3.new_child(seq3, SEMTREX_NOT);
        sl(&mut st3, Some(not3), B);
        sl(&mut st3, Some(seq3), C);

        // (A (D) (C)) — D is not B, should match
        let mut dt3 = Tree::new();
        let r3 = dt3.new_root(A);
        dt3.new_child(r3, D);
        dt3.new_child(r3, C);
        assert!(matcher::t_match(&st3, a3, &dt3, r3));

        // (A (B) (C)) — B IS B, should NOT match
        let mut dt4 = Tree::new();
        let r4 = dt4.new_root(A);
        dt4.new_child(r4, B);
        dt4.new_child(r4, C);
        assert!(!matcher::t_match(&st3, a3, &dt4, r4));
    }
}
