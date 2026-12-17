//! Semantic tree matching engine.
//!
//! Runs a compiled [`Fsa`] against a data tree, using backtracking to
//! explore alternations and quantifiers. Supports capture groups that
//! record the path and sibling span of matched regions.
//!
//! The primary entry points are:
//!
//! - [`t_match`] — returns `true`/`false` for whether the pattern matches.
//! - [`t_matchr`] — returns `Option<MatchResult>` with captured groups.
//!
//! Maps from C: `__t_match` / `_t_matchr` (semtrex.c).

use ceptr_tree::{NodeId, SemanticID, Surface, Tree};
use ceptr_tree::path;
use ceptr_tree::semantic::semeq;

use crate::fsa::{Fsa, StateData, StateId, NO_STATE, LITERAL_NOT, LITERAL_SET,
                 TRANSITION_NONE, TRANSITION_DOWN, is_transition_pop, is_transition_next};

/// The result of a successful match, containing all captured groups.
#[derive(Debug, Clone)]
pub struct MatchResult {
    /// Top-level captured groups from the match
    pub groups: Vec<MatchGroup>,
}

/// A single captured group from a match.
///
/// Records which symbol was captured, the path to the first matched node,
/// how many consecutive siblings were matched, and any nested child groups.
#[derive(Debug, Clone)]
pub struct MatchGroup {
    /// Unique id for this group (from the semtrex `SEMTREX_GROUP` node)
    pub uid: u32,
    /// The semantic symbol labeling this group
    pub symbol: SemanticID,
    /// Path from data root to the first matched node
    pub path: Vec<i32>,
    /// Number of consecutive sibling nodes matched
    pub sibling_count: i32,
    /// Nested child groups captured within this group
    pub children: Vec<MatchGroup>,
}

#[derive(Clone)]
struct BranchPoint {
    state: StateId,
    transition: i32,
    cursor: Vec<i32>,
    walk_root: Option<NodeId>,
    walk_cursor: Option<Vec<i32>>,
    match_state: Option<MatchState>,
}

#[derive(Debug, Clone)]
struct MatchState {
    group_stack: Vec<MatchGroup>,
    results: Vec<MatchGroup>,
}

impl MatchState {
    fn new() -> Self {
        MatchState { group_stack: Vec::new(), results: Vec::new() }
    }

    fn open_group(&mut self, uid: u32, symbol: SemanticID, cursor: &[i32]) {
        self.group_stack.push(MatchGroup {
            uid, symbol,
            path: cursor.to_vec(),
            sibling_count: 0,
            children: Vec::new(),
        });
    }

    fn close_group(&mut self, cursor: &[i32]) {
        if let Some(mut group) = self.group_stack.pop() {
            group.sibling_count = sibling_count(&group.path, cursor);
            if let Some(parent) = self.group_stack.last_mut() {
                parent.children.push(group);
            } else {
                self.results.push(group);
            }
        }
    }
}

/// Number of siblings a group covered (C `__fix`, semtrex.c:467:
/// `p_end[d] - p[d]`). `p` is the start path, `e` the cursor when the group
/// closed, `d` the start's index in its sibling list. Because GroupClose
/// carries the pop out of a descent, `e` is always in `p`'s sibling list
/// (one past the end if the group ran to the end of its parent), so this one
/// expression covers every case and gives 0 for a group whose body consumed
/// no node. ceptr-js uses the same rule (semtrex-match.ts, `siblingsCount`).
fn sibling_count(p: &[i32], e: &[i32]) -> i32 {
    if p.is_empty() {
        return 1; // group on the matched node itself
    }
    let d = p.len() - 1;
    assert!(
        e.len() == p.len() && e[..d] == p[..d],
        "semtrex: group closed outside its sibling list ({:?} -> {:?})", p, e
    );
    e[d] - p[d]
}

/// Match a data tree against a semtrex pattern.
///
/// Compiles the semtrex tree into an FSA and runs it against `data_tree`
/// starting at `data_root`. Returns `true` if the pattern matches.
///
/// Maps from C: `_t_match` (semtrex.c).
pub fn t_match(semtrex: &Tree, stx_root: NodeId, data_tree: &Tree, data_root: NodeId) -> bool {
    let Ok(fsa) = Fsa::compile(semtrex, stx_root) else { return false };
    match_fsa(&fsa, data_tree, data_root).is_some()
}

/// Match a data tree against a semtrex pattern, returning captured groups.
///
/// Like [`t_match`], but returns a [`MatchResult`] with all capture group
/// data on success, or `None` if the pattern doesn't match.
///
/// Maps from C: `_t_matchr` (semtrex.c).
pub fn t_matchr(semtrex: &Tree, stx_root: NodeId, data_tree: &Tree, data_root: NodeId) -> Option<MatchResult> {
    let fsa = Fsa::compile(semtrex, stx_root).ok()?;
    match_fsa(&fsa, data_tree, data_root)
}

/// Apply a raw i32 transition to the cursor, matching C's __transition().
fn apply_transition(cursor: &mut Vec<i32>, transition: i32) {
    if transition == TRANSITION_DOWN {
        cursor.push(1);
    } else if is_transition_pop(transition) {
        // Pop |transition| levels, then advance to next sibling
        let levels = (-transition) as usize;
        for _ in 0..levels {
            cursor.pop();
        }
        if let Some(last) = cursor.last_mut() {
            *last += 1;
        }
    } else if is_transition_next(transition) {
        // Next sibling
        if let Some(last) = cursor.last_mut() {
            *last += 1;
        }
    }
    // TRANSITION_NONE: no movement
}

/// Core matching engine with backtracking
pub fn match_fsa(fsa: &Fsa, tree: &Tree, root: NodeId) -> Option<MatchResult> {
    let mut stack: Vec<BranchPoint> = Vec::new();
    let mut cursor: Vec<i32> = Vec::new();
    let mut state = fsa.start;
    let mut match_state = MatchState::new();
    let root_depth = path::get_path(tree, root).len();

    loop {
        if state == fsa.match_state { break; }
        if state == NO_STATE {
            if let Some(bp) = stack.pop() {
                state = bp.state;
                if let Some(ms) = bp.match_state {
                    match_state = ms;
                }

                if let Some(walk_root) = bp.walk_root {
                    let mut walk_cursor = bp.walk_cursor;
                    if let Some(node) = path::path_walk(tree, walk_root, &mut walk_cursor) {
                        // Cursors are relative to `root`; strip the root's own
                        // path so walks work on a subtree that has a parent.
                        let node_path = path::get_path(tree, node)[root_depth..].to_vec();
                        stack.push(BranchPoint {
                            state,
                            transition: bp.transition,
                            cursor: node_path.clone(),
                            walk_root: Some(walk_root),
                            walk_cursor,
                            match_state: Some(match_state.clone()),
                        });
                        cursor = node_path;
                    } else {
                        state = NO_STATE;
                    }
                    continue;
                } else {
                    cursor = bp.cursor;
                    apply_transition(&mut cursor, bp.transition);
                    // Verify node exists (unless transition was NONE)
                    if bp.transition != TRANSITION_NONE && !cursor.is_empty() {
                        if path::get_by_path(tree, root, &cursor).is_none() {
                            state = NO_STATE;
                            continue;
                        }
                    }
                }
                continue;
            } else {
                return None;
            }
        }

        let t = path::get_by_path(tree, root, &cursor);
        let sstate = &fsa.states[state];

        match &sstate.data {
            StateData::Symbol { flags, symbols } => {
                let Some(node) = t else { state = NO_STATE; continue; };
                let node_sym = tree.symbol(node);
                let is_set = flags & LITERAL_SET != 0;
                let is_not = flags & LITERAL_NOT != 0;

                let matched = if is_set {
                    let found = symbols.iter().any(|s| semeq(node_sym, *s));
                    if is_not { !found } else { found }
                } else {
                    let found = semeq(node_sym, symbols[0]);
                    if is_not { !found } else { found }
                };

                if !matched { state = NO_STATE; continue; }
                apply_transition(&mut cursor, sstate.transition);
                state = sstate.out;
            }

            StateData::Any => {
                if t.is_none() { state = NO_STATE; continue; }
                apply_transition(&mut cursor, sstate.transition);
                state = sstate.out;
            }

            StateData::Value { flags, values } => {
                let Some(node) = t else { state = NO_STATE; continue; };
                let node_sym = tree.symbol(node);
                let node_surface = tree.surface(node);
                let is_set = flags & LITERAL_SET != 0;
                let is_not = flags & LITERAL_NOT != 0;

                let matched = if is_not {
                    if is_set {
                        values.iter().all(|(sym, surf)| {
                            !(semeq(node_sym, *sym) && surface_eq(node_surface, surf))
                        })
                    } else {
                        !(semeq(node_sym, values[0].0) && surface_eq(node_surface, &values[0].1))
                    }
                } else if is_set {
                    values.iter().any(|(sym, surf)| {
                        semeq(node_sym, *sym) && surface_eq(node_surface, surf)
                    })
                } else {
                    semeq(node_sym, values[0].0) && surface_eq(node_surface, &values[0].1)
                };

                if !matched { state = NO_STATE; continue; }
                apply_transition(&mut cursor, sstate.transition);
                state = sstate.out;
            }

            StateData::Split => {
                stack.push(BranchPoint {
                    state: sstate.out1,
                    transition: sstate.transition1,
                    cursor: cursor.clone(),
                    walk_root: None,
                    walk_cursor: None,
                    match_state: Some(match_state.clone()),
                });
                state = sstate.out;
            }

            StateData::Walk => {
                let walk_root = if cursor.is_empty() {
                    root
                } else {
                    path::get_by_path(tree, root, &cursor).unwrap_or(root)
                };
                let dest = sstate.out;
                stack.push(BranchPoint {
                    state: dest,
                    transition: sstate.transition,
                    cursor: cursor.clone(),
                    walk_root: Some(walk_root),
                    walk_cursor: None,
                    match_state: Some(match_state.clone()),
                });
                state = dest;
            }

            StateData::GroupOpen { symbol, uid } => {
                // The group starts at the cursor even when no node is there
                // (a zero-width group at the end of a sibling list). C fails
                // the match in that case, which semtrex_spec.h marks as broken
                // (testMatchStar @todo); we report the path with siblings 0,
                // as that spec expects.
                match_state.open_group(*uid, *symbol, &cursor);
                state = sstate.out;
            }

            StateData::GroupClose { .. } => {
                match_state.close_group(&cursor);
                // Carry the close's out-edge transition (see fsa.rs GroupClose).
                apply_transition(&mut cursor, sstate.transition);
                state = sstate.out;
            }

            StateData::Descend => {
                if t.is_none() { state = NO_STATE; continue; }
                cursor.push(1);
                state = sstate.out;
            }

            StateData::Not => {
                // ~X covers exactly one node, so it needs a node to cover.
                if t.is_none() || try_inner_match(fsa, tree, root, &cursor, sstate.out) {
                    state = NO_STATE;
                } else {
                    // Inner pattern didn't match: NOT succeeds and consumes the
                    // node, moving on with the out1 edge's transition.
                    apply_transition(&mut cursor, sstate.transition1);
                    state = sstate.out1;
                }
            }

            StateData::Match => { break; }
        }
    }

    if state == fsa.match_state {
        let groups = if !match_state.results.is_empty() {
            match_state.results
        } else if !match_state.group_stack.is_empty() {
            match_state.group_stack
        } else {
            Vec::new()
        };
        // Paths are relative to `root`, the node that was matched: every
        // consumer resolves them against that node (as C does with
        // _t_get(match_tree, path)). For a root node this equals C's
        // _t_get_path. ceptr-js reports the same.
        Some(MatchResult { groups })
    } else {
        None
    }
}

fn try_inner_match(fsa: &Fsa, tree: &Tree, root: NodeId, cursor: &[i32], start_state: StateId) -> bool {
    let mut cursor = cursor.to_vec();
    let mut state = start_state;
    let mut stack: Vec<BranchPoint> = Vec::new();

    loop {
        if state == fsa.match_state { return true; }
        if state == NO_STATE {
            if let Some(bp) = stack.pop() {
                state = bp.state;
                cursor = bp.cursor;
                apply_transition(&mut cursor, bp.transition);
                if bp.transition != TRANSITION_NONE && !cursor.is_empty() {
                    if path::get_by_path(tree, root, &cursor).is_none() {
                        state = NO_STATE;
                        continue;
                    }
                }
                continue;
            }
            return false;
        }

        let t = path::get_by_path(tree, root, &cursor);
        let sstate = &fsa.states[state];

        match &sstate.data {
            StateData::Symbol { flags, symbols } => {
                let Some(node) = t else { state = NO_STATE; continue; };
                let node_sym = tree.symbol(node);
                let is_set = flags & LITERAL_SET != 0;
                let is_not = flags & LITERAL_NOT != 0;
                let matched = if is_set {
                    let found = symbols.iter().any(|s| semeq(node_sym, *s));
                    if is_not { !found } else { found }
                } else {
                    let found = semeq(node_sym, symbols[0]);
                    if is_not { !found } else { found }
                };
                if !matched { state = NO_STATE; continue; }
                apply_transition(&mut cursor, sstate.transition);
                state = sstate.out;
            }
            StateData::Any => {
                if t.is_none() { state = NO_STATE; continue; }
                apply_transition(&mut cursor, sstate.transition);
                state = sstate.out;
            }
            StateData::Value { flags, values } => {
                let Some(node) = t else { state = NO_STATE; continue; };
                let node_sym = tree.symbol(node);
                let node_surface = tree.surface(node);
                let is_set = flags & LITERAL_SET != 0;
                let is_not = flags & LITERAL_NOT != 0;
                let matched = if is_not {
                    if is_set {
                        values.iter().all(|(sym, surf)| !(semeq(node_sym, *sym) && surface_eq(node_surface, surf)))
                    } else {
                        !(semeq(node_sym, values[0].0) && surface_eq(node_surface, &values[0].1))
                    }
                } else if is_set {
                    values.iter().any(|(sym, surf)| semeq(node_sym, *sym) && surface_eq(node_surface, surf))
                } else {
                    semeq(node_sym, values[0].0) && surface_eq(node_surface, &values[0].1)
                };
                if !matched { state = NO_STATE; continue; }
                apply_transition(&mut cursor, sstate.transition);
                state = sstate.out;
            }
            StateData::Split => {
                stack.push(BranchPoint {
                    state: sstate.out1,
                    transition: sstate.transition1,
                    cursor: cursor.clone(),
                    walk_root: None,
                    walk_cursor: None,
                    match_state: None,
                });
                state = sstate.out;
            }
            StateData::Descend => {
                if t.is_none() { state = NO_STATE; continue; }
                cursor.push(1);
                state = sstate.out;
            }
            StateData::GroupOpen { .. } => {
                // In NOT context, we don't track groups — just advance
                state = sstate.out;
            }
            StateData::GroupClose { .. } => {
                state = sstate.out;
            }
            StateData::Walk => {
                // Walk: try current position first, then BFS through tree
                if t.is_some() {
                    stack.push(BranchPoint {
                        state: sstate.out,
                        transition: TRANSITION_NONE,
                        cursor: {
                            let mut c = cursor.clone();
                            // Try next sibling or descend
                            if let Some(last) = c.last_mut() {
                                *last += 1;
                            }
                            c
                        },
                        walk_root: None,
                        walk_cursor: None,
                        match_state: None,
                    });
                    state = sstate.out;
                } else {
                    state = NO_STATE;
                }
            }
            StateData::Not => {
                // Nested NOT inside try_inner_match: run recursively
                let inner = try_inner_match(fsa, tree, root, &cursor, sstate.out);
                if inner {
                    state = NO_STATE;
                } else {
                    state = sstate.out1;
                }
            }
            _ => {
                state = sstate.out;
            }
        }
    }
}

fn surface_eq(a: &Surface, b: &Surface) -> bool {
    match (a, b) {
        (Surface::Integer(x), Surface::Integer(y)) => x == y,
        (Surface::Integer64(x), Surface::Integer64(y)) => x == y,
        (Surface::Float(x), Surface::Float(y)) => (x - y).abs() < f32::EPSILON,
        (Surface::Char(x), Surface::Char(y)) => x == y,
        (Surface::Boolean(x), Surface::Boolean(y)) => x == y,
        (Surface::String(x), Surface::String(y)) => x == y,
        (Surface::Symbol(x), Surface::Symbol(y)) => semeq(*x, *y),
        (Surface::None, Surface::None) => true,
        _ => false,
    }
}
