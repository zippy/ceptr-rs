//! Finite State Automaton for semtrex pattern matching.
//! Maps from semtrex.h/semtrex.c FSA construction.
//!
//! Based on Russ Cox's NFA construction for regular expressions,
//! adapted for semantic tree matching.
//!
//! The key to understanding transitions:
//! - In C, transition is an i32: 0 = next sibling, 1 = down, <0 = pop N levels, 0x8000 = none
//! - States are created with transition = level (0 or negative)
//! - patch() adjusts: transition += -patch_level
//! - This naturally computes the correct pop count between different tree depths

use ceptr_tree::{NodeId, SemanticID, Surface, Tree};
use ceptr_tree::semantic::semeq;

/// Index into [`Fsa::states`].
pub type StateId = usize;

/// Sentinel: no state (dangling output).
pub const NO_STATE: StateId = usize::MAX;

/// Sentinel transition: no cursor movement. C uses 0x8000.
pub const TRANSITION_NONE: i32 = 0x7FFF;
/// Transition: descend into first child.
pub const TRANSITION_DOWN: i32 = 1;

/// Returns `true` for pop transitions (negative values).
pub fn is_transition_pop(t: i32) -> bool { t < 0 }
/// Returns `true` for next-sibling transition (value 0).
pub fn is_transition_next(t: i32) -> bool { t == 0 }

/// Flag: negate the symbol/value match.
pub const LITERAL_NOT: u32 = 0x01;
/// Flag: match against a set of symbols/values.
pub const LITERAL_SET: u32 = 0x02;

/// Data payload for each FSA state, replacing C's `STypeData` union.
///
/// Each variant corresponds to one of the semtrex node types and determines
/// how the state matches against data tree nodes.
#[derive(Debug, Clone)]
pub enum StateData {
    /// Match a specific symbol (or set of symbols). Maps from C: `StateSymbol`.
    Symbol { flags: u32, symbols: Vec<SemanticID> },
    /// Match any symbol. Maps from C: `StateAny`.
    Any,
    /// Match a node by its surface value. Maps from C: `StateValue`.
    Value { flags: u32, values: Vec<(SemanticID, Surface)> },
    /// Non-deterministic branch point (two outgoing edges). Maps from C: `StateSplit`.
    Split,
    /// Terminal accepting state. Maps from C: `StateMatch`.
    Match,
    /// Begin a capture group. Maps from C: `StateGroupOpen`.
    GroupOpen { symbol: SemanticID, uid: u32 },
    /// End a capture group, referencing its opening state. Maps from C: `StateGroupClose`.
    GroupClose { open_state: StateId },
    /// Require descending into children. Maps from C: `StateDescend`.
    Descend,
    /// Walk the tree (depth-first) until a match is found. Maps from C: `StateWalk`.
    Walk,
    /// Negate the following match. Maps from C: `StateNot`.
    Not,
}

impl StateData {
    /// Whether this state type consumes a tree node (advances cursor)
    pub fn is_consuming(&self) -> bool {
        // Not consumes the one node it covers (its out1 edge moves on like a
        // literal's); this matters only for that edge's transition.
        matches!(self, StateData::Symbol { .. } | StateData::Any | StateData::Value { .. } | StateData::Not)
    }
}

/// A single state in the compiled FSA.
///
/// Maps from C's `struct SState` (semtrex.h). Each state has primary and
/// secondary outputs (`out`/`out1`) with associated transitions that
/// control cursor movement in the data tree.
#[derive(Debug, Clone)]
pub struct SState {
    pub data: StateData,
    pub out: StateId,
    pub transition: i32,
    pub out1: StateId,
    pub transition1: i32,
}

/// A compiled finite-state automaton for matching against data trees.
///
/// Built from a semtrex pattern tree via [`Fsa::compile`]. Contains a vector
/// of [`SState`]s, a start state, and a terminal match state.
#[derive(Debug)]
pub struct Fsa {
    /// All states in the automaton
    pub states: Vec<SState>,
    /// Entry point state
    pub start: StateId,
    /// Terminal accepting state
    pub match_state: StateId,
}

struct Fragment {
    start: StateId,
    /// (state_id, which_out: 0=out, 1=out1)
    dangling: Vec<(StateId, u8)>,
}

impl Fsa {
    /// Compile a semtrex pattern tree into a finite-state automaton.
    ///
    /// The semtrex tree rooted at `root` is traversed recursively, building
    /// NFA fragments that are linked together with appropriate transitions.
    ///
    /// # Errors
    ///
    /// Returns `Err` if the semtrex tree contains invalid structure (e.g.,
    /// wrong child count for a quantifier node, missing symbol surface).
    pub fn compile(tree: &Tree, root: NodeId) -> Result<Fsa, String> {
        let mut fsa = Fsa {
            states: Vec::new(),
            start: NO_STATE,
            match_state: NO_STATE,
        };

        let match_id = fsa.add_state(SState {
            data: StateData::Match,
            out: NO_STATE,
            transition: TRANSITION_NONE,
            out1: NO_STATE,
            transition1: TRANSITION_NONE,
        });
        fsa.match_state = match_id;

        let mut group_id: u32 = 0;
        let frag = fsa.build_fragment(tree, root, 0, &mut group_id)?;
        fsa.start = frag.start;
        fsa.patch(&frag.dangling, match_id, 0);

        Ok(fsa)
    }

    fn add_state(&mut self, state: SState) -> StateId {
        let id = self.states.len();
        self.states.push(state);
        id
    }

    /// Patch dangling outputs to point to target.
    /// Adjusts transitions: transition += -level
    /// This matches C's patch() exactly.
    fn patch(&mut self, dangling: &[(StateId, u8)], target: StateId, level: i32) {
        for &(state_id, which) in dangling {
            let state = &mut self.states[state_id];
            let (tr, out) = if which == 0 {
                (&mut state.transition, &mut state.out)
            } else {
                (&mut state.transition1, &mut state.out1)
            };

            if *tr != TRANSITION_NONE {
                *tr += -level;
                // If transition ends up at 0 and state doesn't consume, set to none
                if *tr == 0 && !state.data.is_consuming() {
                    *tr = TRANSITION_NONE;
                }
            }
            *out = target;
        }
    }

    fn build_fragment(&mut self, tree: &Tree, node: NodeId, level: i32, group_id: &mut u32) -> Result<Fragment, String> {
        use ceptr_tree::base_defs::*;

        let sym = tree.symbol(node);
        let child_count = tree.children(node);

        if semeq(sym, SEMTREX_SYMBOL_LITERAL) || semeq(sym, SEMTREX_SYMBOL_LITERAL_NOT) {
            let is_not = semeq(sym, SEMTREX_SYMBOL_LITERAL_NOT);
            let first_child = tree.child(node, 1);
            let first_sym = tree.symbol(first_child);
            let is_set = semeq(first_sym, SEMTREX_SYMBOL_SET);

            let symbols = if is_set {
                (1..=tree.children(first_child))
                    .filter_map(|i| {
                        let s = tree.child(first_child, i);
                        if let Surface::Symbol(sid) = tree.surface(s) { Some(*sid) } else { None }
                    })
                    .collect()
            } else if let Surface::Symbol(sid) = tree.surface(first_child) {
                vec![*sid]
            } else {
                return Err("SEMTREX_SYMBOL must have Symbol surface".into());
            };

            let mut flags = 0;
            if is_not { flags |= LITERAL_NOT; }
            if is_set { flags |= LITERAL_SET; }

            // C: state(StateSymbol, statesP, level) -> transition = level
            let state_id = self.add_state(SState {
                data: StateData::Symbol { flags, symbols },
                out: NO_STATE,
                transition: level,
                out1: NO_STATE,
                transition1: TRANSITION_NONE,
            });

            if child_count > 1 {
                let child_frag = self.build_fragment(tree, tree.child(node, 2), level - 1, group_id)?;
                self.states[state_id].out = child_frag.start;
                self.states[state_id].transition = TRANSITION_DOWN;
                Ok(Fragment { start: state_id, dangling: child_frag.dangling })
            } else {
                Ok(Fragment { start: state_id, dangling: vec![(state_id, 0)] })
            }
        } else if semeq(sym, SEMTREX_SYMBOL_ANY) {
            let state_id = self.add_state(SState {
                data: StateData::Any,
                out: NO_STATE,
                transition: level,
                out1: NO_STATE,
                transition1: TRANSITION_NONE,
            });

            if child_count > 0 {
                let child_frag = self.build_fragment(tree, tree.child(node, 1), level - 1, group_id)?;
                self.states[state_id].out = child_frag.start;
                self.states[state_id].transition = TRANSITION_DOWN;
                Ok(Fragment { start: state_id, dangling: child_frag.dangling })
            } else {
                Ok(Fragment { start: state_id, dangling: vec![(state_id, 0)] })
            }
        } else if semeq(sym, SEMTREX_VALUE_LITERAL) || semeq(sym, SEMTREX_VALUE_LITERAL_NOT) {
            let is_not = semeq(sym, SEMTREX_VALUE_LITERAL_NOT);
            let first_child = tree.child(node, 1);
            let first_sym = tree.symbol(first_child);
            let is_set = semeq(first_sym, SEMTREX_VALUE_SET);

            let mut flags = 0;
            if is_not { flags |= LITERAL_NOT; }
            if is_set { flags |= LITERAL_SET; }

            let values = if is_set {
                (1..=tree.children(first_child))
                    .map(|i| {
                        let v = tree.child(first_child, i);
                        (tree.symbol(v), tree.surface(v).clone())
                    })
                    .collect()
            } else {
                vec![(tree.symbol(first_child), tree.surface(first_child).clone())]
            };

            let state_id = self.add_state(SState {
                data: StateData::Value { flags, values },
                out: NO_STATE,
                transition: level,
                out1: NO_STATE,
                transition1: TRANSITION_NONE,
            });

            Ok(Fragment { start: state_id, dangling: vec![(state_id, 0)] })
        } else if semeq(sym, SEMTREX_SEQUENCE) {
            if child_count == 0 {
                return Err("Sequence must have children".into());
            }

            let mut last_frag: Option<Fragment> = None;
            for i in (1..=child_count).rev() {
                let child = tree.child(node, i);
                let frag = self.build_fragment(tree, child, level, group_id)?;
                if let Some(next) = last_frag {
                    self.patch(&frag.dangling, next.start, level);
                    last_frag = Some(Fragment { start: frag.start, dangling: next.dangling });
                } else {
                    last_frag = Some(frag);
                }
            }
            Ok(last_frag.unwrap())
        } else if semeq(sym, SEMTREX_OR) {
            if child_count != 2 {
                return Err("Or must have 2 children".into());
            }

            let split_id = self.add_state(SState {
                data: StateData::Split,
                out: NO_STATE,
                transition: TRANSITION_NONE,
                out1: NO_STATE,
                transition1: TRANSITION_NONE,
            });

            let frag1 = self.build_fragment(tree, tree.child(node, 1), level, group_id)?;
            let frag2 = self.build_fragment(tree, tree.child(node, 2), level, group_id)?;

            self.states[split_id].out = frag1.start;
            self.states[split_id].out1 = frag2.start;

            let mut dangling = frag1.dangling;
            dangling.extend(frag2.dangling);
            Ok(Fragment { start: split_id, dangling })
        } else if semeq(sym, SEMTREX_ZERO_OR_MORE) {
            if child_count != 1 {
                return Err("Star must have 1 child".into());
            }

            // C: state(StateSplit, statesP, level), then transition = TransitionNone
            let split_id = self.add_state(SState {
                data: StateData::Split,
                out: NO_STATE,
                transition: TRANSITION_NONE,
                out1: NO_STATE,
                transition1: level,
            });

            let frag = self.build_fragment(tree, tree.child(node, 1), level, group_id)?;
            self.states[split_id].out = frag.start;
            self.patch(&frag.dangling, split_id, level);

            Ok(Fragment { start: split_id, dangling: vec![(split_id, 1)] })
        } else if semeq(sym, SEMTREX_ONE_OR_MORE) {
            if child_count != 1 {
                return Err("Plus must have 1 child".into());
            }

            let split_id = self.add_state(SState {
                data: StateData::Split,
                out: NO_STATE,
                transition: TRANSITION_NONE,
                out1: NO_STATE,
                transition1: level,
            });

            let frag = self.build_fragment(tree, tree.child(node, 1), level, group_id)?;
            self.states[split_id].out = frag.start;
            self.patch(&frag.dangling, split_id, level);

            Ok(Fragment { start: frag.start, dangling: vec![(split_id, 1)] })
        } else if semeq(sym, SEMTREX_ZERO_OR_ONE) {
            if child_count != 1 {
                return Err("Question must have 1 child".into());
            }

            let split_id = self.add_state(SState {
                data: StateData::Split,
                out: NO_STATE,
                transition: TRANSITION_NONE,
                out1: NO_STATE,
                transition1: level,
            });

            let frag = self.build_fragment(tree, tree.child(node, 1), level, group_id)?;
            self.states[split_id].out = frag.start;

            let mut dangling = frag.dangling;
            dangling.push((split_id, 1));
            Ok(Fragment { start: split_id, dangling })
        } else if semeq(sym, SEMTREX_GROUP) {
            if child_count != 1 {
                return Err("Group must have 1 child".into());
            }

            *group_id += 1;
            let uid = *group_id;

            let group_symbol = if let Surface::Symbol(s) = tree.surface(node) {
                *s
            } else {
                return Err("SEMTREX_GROUP must have Symbol surface".into());
            };

            let open_id = self.add_state(SState {
                data: StateData::GroupOpen { symbol: group_symbol, uid },
                out: NO_STATE,
                transition: TRANSITION_NONE,
                out1: NO_STATE,
                transition1: TRANSITION_NONE,
            });

            let frag = self.build_fragment(tree, tree.child(node, 1), level, group_id)?;
            self.states[open_id].out = frag.start;

            // The close's out edge carries the transition from the group's
            // level to whatever follows, so a group whose body ends deeper
            // (e.g. a nested group inside a descent) pops the cursor back
            // before the rest of the pattern. C leaves this edge
            // TransitionNone and then fails or miscounts those matches
            // (same choice as ceptr-js semtrex-fsa.ts).
            let close_id = self.add_state(SState {
                data: StateData::GroupClose { open_state: open_id },
                out: NO_STATE,
                transition: level,
                out1: NO_STATE,
                transition1: TRANSITION_NONE,
            });

            self.patch(&frag.dangling, close_id, level);

            Ok(Fragment { start: open_id, dangling: vec![(close_id, 0)] })
        } else if semeq(sym, SEMTREX_DESCEND) {
            if child_count != 1 {
                return Err("Descend must have 1 child".into());
            }

            let state_id = self.add_state(SState {
                data: StateData::Descend,
                out: NO_STATE,
                transition: TRANSITION_DOWN,
                out1: NO_STATE,
                transition1: TRANSITION_NONE,
            });

            let frag = self.build_fragment(tree, tree.child(node, 1), level - 1, group_id)?;
            self.states[state_id].out = frag.start;

            Ok(Fragment { start: state_id, dangling: frag.dangling })
        } else if semeq(sym, SEMTREX_WALK) {
            if child_count != 1 {
                return Err("Walk must have 1 child".into());
            }

            let state_id = self.add_state(SState {
                data: StateData::Walk,
                out: NO_STATE,
                transition: TRANSITION_NONE,
                out1: NO_STATE,
                transition1: TRANSITION_NONE,
            });

            let frag = self.build_fragment(tree, tree.child(node, 1), level, group_id)?;
            self.states[state_id].out = frag.start;

            Ok(Fragment { start: state_id, dangling: frag.dangling })
        } else if semeq(sym, SEMTREX_NOT) {
            if child_count != 1 {
                return Err("Not must have 1 child".into());
            }

            let state_id = self.add_state(SState {
                data: StateData::Not,
                out: NO_STATE,
                transition: TRANSITION_NONE,
                out1: NO_STATE,
                // ~X consumes one node: its exit edge moves on like a literal's.
                transition1: level,
            });

            let frag = self.build_fragment(tree, tree.child(node, 1), level, group_id)?;
            self.states[state_id].out = frag.start;

            let mut dangling = frag.dangling;
            dangling.push((state_id, 1));
            Ok(Fragment { start: state_id, dangling })
        } else {
            Err(format!("Unknown SEMTREX symbol: {:?}", sym))
        }
    }

    /// Dump a single FSA state to a human-readable string.
    ///
    /// Maps from C: `__stx_dump_state` (semtrex.c:2052).
    pub fn dump_state(&self, state_id: StateId) -> String {
        let state = &self.states[state_id];
        match &state.data {
            StateData::Match => "(M)".to_string(),
            StateData::GroupOpen { symbol, uid } =>
                format!("{{{uid}:{}.{}.{}", symbol.context, symbol.semtype, symbol.id),
            StateData::GroupClose { open_state } => {
                if let StateData::GroupOpen { symbol, uid } = &self.states[*open_state].data {
                    format!("{uid}:{}.{}.{}}}", symbol.context, symbol.semtype, symbol.id)
                } else {
                    "}".to_string()
                }
            }
            StateData::Symbol { flags, symbols } => {
                let not = if flags & LITERAL_NOT != 0 { "!" } else { "" };
                let syms: Vec<String> = symbols.iter()
                    .map(|s| format!("{}.{}.{}", s.context, s.semtype, s.id))
                    .collect();
                format!("({not}{})", syms.join(","))
            }
            StateData::Value { flags, .. } => {
                let not = if flags & LITERAL_NOT != 0 { "!" } else { "" };
                format!("({not}V)")
            }
            StateData::Any => "(.)".to_string(),
            StateData::Descend => "(/)".to_string(),
            StateData::Not => "(~)".to_string(),
            StateData::Split => "(S)".to_string(),
            StateData::Walk => "(%)".to_string(),
        }
    }

    /// Format a transition value for display.
    fn transition_str(t: i32) -> &'static str {
        if t == TRANSITION_NONE { "." }
        else if t == TRANSITION_DOWN { "D" }
        else if t == 0 { "N" }
        else { "P" } // pop
    }

    /// Dump the entire FSA to a human-readable string.
    ///
    /// Traverses from the start state, following `out` and `out1` links,
    /// printing each state and its transitions. Handles cycles by tracking
    /// visited states.
    ///
    /// Maps from C: `_stx_dump` + `__stx_dump` (semtrex.c:2114-2139).
    pub fn dump(&self) -> String {
        let mut buf = String::new();
        let mut visited = vec![false; self.states.len()];
        self.dump_recursive(self.start, &mut buf, &mut visited);
        buf
    }

    fn dump_recursive(&self, state_id: StateId, buf: &mut String, visited: &mut Vec<bool>) {
        if state_id == NO_STATE || state_id >= self.states.len() {
            return;
        }
        if visited[state_id] {
            buf.push('X');
            return;
        }
        visited[state_id] = true;

        buf.push_str(&self.dump_state(state_id));

        let state = &self.states[state_id];
        if state.out != NO_STATE {
            buf.push_str(&format!("-{}->", Self::transition_str(state.transition)));
            self.dump_recursive(state.out, buf, visited);
        }
        if state.out1 != NO_STATE {
            buf.push_str(&format!("[-{}->", Self::transition_str(state.transition1)));
            self.dump_recursive(state.out1, buf, visited);
            buf.push(']');
        }
    }
}
