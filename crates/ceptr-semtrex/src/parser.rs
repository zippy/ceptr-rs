//! Semtrex text notation: dump (tree→text) and parse (text→tree).
//!
//! Provides bidirectional conversion between semtrex pattern trees and
//! a human-readable text notation like `/A/(B*,C)`.
//!
//! - [`dump_semtrex`] converts a semtrex tree to text, using a caller-supplied
//!   function to resolve [`SemanticID`]s to name strings.
//! - [`parse_semtrex`] parses text notation into a semtrex tree, using a
//!   caller-supplied function to resolve name strings to [`SemanticID`]s.
//!
//! The C version uses semtrex itself to tokenize/parse (a bootstrap approach).
//! This Rust version uses a clean recursive descent parser instead.
//!
//! Maps from C: `_dump_semtrex`, `parseSemtrex` (semtrex.c).

use ceptr_tree::{NodeId, SemanticID, Surface, Tree};
use ceptr_tree::base_defs;
use ceptr_tree::semantic::semeq;

// ============================================================
// DUMP: tree-to-text
// ============================================================

/// Convert a semtrex tree to its text notation.
///
/// Walks the semtrex tree rooted at `root` and produces a string like
/// `/A/(B*,C)`. The `name_fn` callback resolves each [`SemanticID`] to
/// its human-readable name.
///
/// Maps from `_dump_semtrex` (semtrex.c:1096).
pub fn dump_semtrex<F>(tree: &Tree, root: NodeId, name_fn: &F) -> String
where F: Fn(SemanticID) -> String
{
    format!("/{}", dump_inner(tree, root, name_fn))
}

fn dump_inner<F>(tree: &Tree, node: NodeId, name_fn: &F) -> String
where F: Fn(SemanticID) -> String
{
    let sym = tree.symbol(node);

    if semeq(sym, base_defs::SEMTREX_VALUE_LITERAL) || semeq(sym, base_defs::SEMTREX_VALUE_LITERAL_NOT) {
        let is_not = semeq(sym, base_defs::SEMTREX_VALUE_LITERAL_NOT);
        let first = tree.child(node, 1);
        let first_sym = tree.symbol(first);
        let is_set = semeq(first_sym, base_defs::SEMTREX_VALUE_SET);

        let (values_parent, count) = if is_set {
            (first, tree.children(first))
        } else {
            (node, 1)
        };

        let v1 = if is_set { tree.child(values_parent, 1) } else { first };
        let sym_name = name_fn(tree.symbol(v1));

        let mut buf = sym_name;
        if is_not { buf.push('!'); }
        buf.push('=');

        if count > 1 { buf.push('{'); }
        for i in 1..=count {
            let v = tree.child(values_parent, i);
            format_surface(&mut buf, tree.surface(v));
            if i < count { buf.push(','); }
        }
        if count > 1 { buf.push('}'); }

        buf
    } else if semeq(sym, base_defs::SEMTREX_SYMBOL_LITERAL) || semeq(sym, base_defs::SEMTREX_SYMBOL_LITERAL_NOT) {
        let is_not = semeq(sym, base_defs::SEMTREX_SYMBOL_LITERAL_NOT);
        let first = tree.child(node, 1);
        let first_sym = tree.symbol(first);
        let is_set = semeq(first_sym, base_defs::SEMTREX_SYMBOL_SET);

        let mut buf = String::new();
        if is_not { buf.push('!'); }

        if is_set {
            buf.push('{');
            let count = tree.children(first);
            for i in 1..=count {
                let s = tree.child(first, i);
                if let Surface::Symbol(sid) = tree.surface(s) {
                    buf.push_str(&name_fn(*sid));
                }
                if i < count { buf.push(','); }
            }
            buf.push('}');
        } else if let Surface::Symbol(sid) = tree.surface(first) {
            buf.push_str(&name_fn(*sid));
        }

        // Check for children (descend pattern)
        let child_count = tree.children(node);
        let skip = 1; // skip the SEMTREX_SYMBOL child
        if child_count > skip {
            let sub = tree.child(node, 1 + skip);
            let sub_sym = tree.symbol(sub);
            let has_child = if semeq(sub_sym, base_defs::SEMTREX_SYMBOL_LITERAL)
                || semeq(sub_sym, base_defs::SEMTREX_SYMBOL_LITERAL_NOT) { 2 } else { 1 };
            let inner = dump_inner(tree, sub, name_fn);
            if tree.children(sub) > has_child {
                format!("{}/({inner})", buf)
            } else {
                format!("{}/{inner}", buf)
            }
        } else {
            buf
        }
    } else if semeq(sym, base_defs::SEMTREX_SYMBOL_ANY) {
        let buf = ".".to_string();
        if tree.children(node) > 0 {
            let sub = tree.child(node, 1);
            let sub_sym = tree.symbol(sub);
            let has_child = if semeq(sub_sym, base_defs::SEMTREX_SYMBOL_LITERAL)
                || semeq(sub_sym, base_defs::SEMTREX_SYMBOL_LITERAL_NOT) { 2 } else { 1 };
            let inner = dump_inner(tree, sub, name_fn);
            if tree.children(sub) > has_child {
                format!("{buf}/({inner})")
            } else {
                format!("{buf}/{inner}")
            }
        } else {
            buf
        }
    } else if semeq(sym, base_defs::SEMTREX_SEQUENCE) {
        let mut parts = Vec::new();
        for i in 1..=tree.children(node) {
            parts.push(dump_inner(tree, tree.child(node, i), name_fn));
        }
        parts.join(",")
    } else if semeq(sym, base_defs::SEMTREX_OR) {
        let t1 = tree.child(node, 1);
        let s1 = dump_inner(tree, t1, name_fn);
        let t1_sym = tree.symbol(t1);
        let has_child1 = if semeq(t1_sym, base_defs::SEMTREX_SYMBOL_LITERAL)
            || semeq(t1_sym, base_defs::SEMTREX_SYMBOL_LITERAL_NOT) { 2 } else { 1 };
        let left = if tree.children(t1) > has_child1 {
            format!("({s1})")
        } else {
            s1
        };

        let t2 = tree.child(node, 2);
        let s2 = dump_inner(tree, t2, name_fn);
        let t2_sym = tree.symbol(t2);
        let has_child2 = if semeq(t2_sym, base_defs::SEMTREX_SYMBOL_LITERAL)
            || semeq(t2_sym, base_defs::SEMTREX_SYMBOL_LITERAL_NOT) { 2 } else { 1 };
        let right = if tree.children(t2) > has_child2 {
            format!("({s2})")
        } else {
            s2
        };

        format!("{left}|{right}")
    } else if semeq(sym, base_defs::SEMTREX_ZERO_OR_MORE) {
        dump_multi(tree, node, "*", name_fn)
    } else if semeq(sym, base_defs::SEMTREX_ONE_OR_MORE) {
        dump_multi(tree, node, "+", name_fn)
    } else if semeq(sym, base_defs::SEMTREX_ZERO_OR_ONE) {
        dump_multi(tree, node, "?", name_fn)
    } else if semeq(sym, base_defs::SEMTREX_GROUP) {
        if let Surface::Symbol(group_sym) = tree.surface(node) {
            let name = name_fn(*group_sym);
            let inner = dump_inner(tree, tree.child(node, 1), name_fn);
            format!("<{name}:{inner}>")
        } else {
            let inner = dump_inner(tree, tree.child(node, 1), name_fn);
            format!("<{inner}>")
        }
    } else if semeq(sym, base_defs::SEMTREX_DESCEND) {
        let inner = dump_inner(tree, tree.child(node, 1), name_fn);
        format!("/{inner}")
    } else if semeq(sym, base_defs::SEMTREX_WALK) {
        let inner = dump_inner(tree, tree.child(node, 1), name_fn);
        format!("%{inner}")
    } else if semeq(sym, base_defs::SEMTREX_NOT) {
        let inner = dump_inner(tree, tree.child(node, 1), name_fn);
        format!("~{inner}")
    } else {
        format!("<?{:?}>", sym)
    }
}

fn dump_multi<F>(tree: &Tree, node: NodeId, quantifier: &str, name_fn: &F) -> String
where F: Fn(SemanticID) -> String
{
    let sub = tree.child(node, 1);
    let sub_sym = tree.symbol(sub);
    let has_child = if semeq(sub_sym, base_defs::SEMTREX_SYMBOL_LITERAL)
        || semeq(sub_sym, base_defs::SEMTREX_SYMBOL_LITERAL_NOT) { 2 } else { 1 };
    let inner = dump_inner(tree, sub, name_fn);
    let needs_parens = tree.children(sub) > has_child
        || semeq(sub_sym, base_defs::SEMTREX_SEQUENCE);

    if needs_parens {
        format!("({inner}){quantifier}")
    } else {
        format!("{inner}{quantifier}")
    }
}

fn format_surface(buf: &mut String, surface: &Surface) {
    match surface {
        Surface::String(s) => { buf.push('"'); buf.push_str(s); buf.push('"'); }
        Surface::Char(c) => { buf.push('\''); buf.push(*c as char); buf.push('\''); }
        Surface::Integer(n) => { buf.push_str(&n.to_string()); }
        Surface::Float(f) => { buf.push_str(&format!("{:.6}", f)); }
        Surface::Integer64(n) => { buf.push_str(&n.to_string()); }
        _ => { buf.push_str("???"); }
    }
}

// ============================================================
// PARSE: text-to-tree (recursive descent parser)
// ============================================================

/// Parse semtrex text notation into a semtrex tree.
///
/// The `input` string must start with `/`. The `resolve_fn` callback maps
/// symbol name strings (e.g., `"BOOLEAN"`) to their [`SemanticID`]s.
///
/// Returns the root [`NodeId`] of the constructed semtrex tree.
///
/// # Errors
///
/// Returns `Err` on syntax errors or if `resolve_fn` cannot resolve a name.
///
/// # Examples
///
/// ```
/// use ceptr_tree::Tree;
/// use ceptr_semtrex::parser::parse_semtrex;
///
/// let resolve = |name: &str| ceptr_tree::base_defs::base_def_name_to_id(name);
/// let mut tree = Tree::new();
/// let root = parse_semtrex(&mut tree, "/BOOLEAN", &resolve).unwrap();
/// ```
///
/// Maps from `parseSemtrex` (semtrex.c:1298).
pub fn parse_semtrex<F>(tree: &mut Tree, input: &str, resolve_fn: &F) -> Result<NodeId, String>
where F: Fn(&str) -> Option<SemanticID>
{
    let input = input.trim();
    if !input.starts_with('/') {
        return Err("Semtrex must start with '/'".into());
    }
    let mut parser = Parser {
        input: input.as_bytes(),
        pos: 1, // skip leading '/'
        tree,
        resolve_fn,
    };
    let root = parser.parse_or()?;
    if parser.pos < parser.input.len() {
        return Err(format!("Unexpected character at position {}: '{}'",
            parser.pos, parser.input[parser.pos] as char));
    }
    Ok(root)
}

struct Parser<'a, 't, F> {
    input: &'a [u8],
    pos: usize,
    tree: &'t mut Tree,
    resolve_fn: &'a F,
}

impl<'a, 't, F> Parser<'a, 't, F>
where F: Fn(&str) -> Option<SemanticID>
{
    fn peek(&self) -> Option<u8> {
        self.input.get(self.pos).copied()
    }

    fn advance(&mut self) -> Option<u8> {
        let c = self.input.get(self.pos).copied();
        if c.is_some() { self.pos += 1; }
        c
    }

    fn expect(&mut self, ch: u8) -> Result<(), String> {
        match self.advance() {
            Some(c) if c == ch => Ok(()),
            Some(c) => Err(format!("Expected '{}' but found '{}' at pos {}", ch as char, c as char, self.pos - 1)),
            None => Err(format!("Expected '{}' but hit end of input", ch as char)),
        }
    }

    fn at_end(&self) -> bool {
        self.pos >= self.input.len()
    }

    fn is_label_char(c: u8) -> bool {
        c.is_ascii_alphanumeric() || c == b'_' || c == b'.'
    }

    fn read_label(&mut self) -> Result<String, String> {
        let start = self.pos;
        while self.pos < self.input.len() && Self::is_label_char(self.input[self.pos]) {
            self.pos += 1;
        }
        if self.pos == start {
            return Err(format!("Expected label at position {}", self.pos));
        }
        Ok(String::from_utf8_lossy(&self.input[start..self.pos]).to_string())
    }

    fn resolve_symbol(&self, name: &str) -> Result<SemanticID, String> {
        (self.resolve_fn)(name)
            .ok_or_else(|| format!("Unknown symbol: '{}'", name))
    }

    /// Parse OR expression: term ('|' term)*
    /// OR is left-associative (matching C behavior: A|B|C => (A|B)|C)
    fn parse_or(&mut self) -> Result<NodeId, String> {
        let mut left = self.parse_sequence()?;

        while self.peek() == Some(b'|') {
            self.advance();
            let right = self.parse_sequence()?;
            let or_node = self.tree.new_root(base_defs::SEMTREX_OR);
            self.tree.reparent(left, or_node);
            self.tree.reparent(right, or_node);
            left = or_node;
        }

        Ok(left)
    }

    /// Parse comma-separated sequence: factor (',' factor)*
    fn parse_sequence(&mut self) -> Result<NodeId, String> {
        let first = self.parse_factor()?;

        if self.peek() != Some(b',') {
            return Ok(first);
        }

        let seq = self.tree.new_root(base_defs::SEMTREX_SEQUENCE);
        self.tree.reparent(first, seq);

        while self.peek() == Some(b',') {
            self.advance();
            let next = self.parse_factor()?;
            self.tree.reparent(next, seq);
        }

        Ok(seq)
    }

    /// Parse factor: atom with optional postfix quantifier
    fn parse_factor(&mut self) -> Result<NodeId, String> {
        let atom = self.parse_atom()?;

        match self.peek() {
            Some(b'*') => {
                self.advance();
                let star = self.tree.new_root(base_defs::SEMTREX_ZERO_OR_MORE);
                self.tree.reparent(atom, star);
                Ok(star)
            }
            Some(b'+') => {
                self.advance();
                let plus = self.tree.new_root(base_defs::SEMTREX_ONE_OR_MORE);
                self.tree.reparent(atom, plus);
                Ok(plus)
            }
            Some(b'?') => {
                self.advance();
                let q = self.tree.new_root(base_defs::SEMTREX_ZERO_OR_ONE);
                self.tree.reparent(atom, q);
                Ok(q)
            }
            _ => Ok(atom),
        }
    }

    /// Parse an atom: group, walk, not, descend, any, value_literal, symbol_literal
    fn parse_atom(&mut self) -> Result<NodeId, String> {
        match self.peek() {
            Some(b'<') => self.parse_group(),
            Some(b'%') => self.parse_walk(),
            Some(b'~') => self.parse_not(),
            Some(b'/') => self.parse_descend(),
            Some(b'.') => self.parse_any(),
            Some(b'(') => self.parse_paren(),
            Some(b'!') => self.parse_negated(),
            Some(b'{') => self.parse_symbol_set(false),
            Some(c) if Self::is_label_char(c) => self.parse_label_or_value(),
            Some(c) => Err(format!("Unexpected character '{}' at position {}", c as char, self.pos)),
            None => Err("Unexpected end of input".into()),
        }
    }

    /// Parse parenthesized expression: '(' expr ')'
    fn parse_paren(&mut self) -> Result<NodeId, String> {
        self.expect(b'(')?;
        let node = self.parse_or()?;
        self.expect(b')')?;
        Ok(node)
    }

    /// Parse group: '<' LABEL ':' expr '>'
    fn parse_group(&mut self) -> Result<NodeId, String> {
        self.expect(b'<')?;
        let label = self.read_label()?;
        self.expect(b':')?;
        let group_sym = self.resolve_symbol(&label)?;
        let group = self.tree.new_root(base_defs::SEMTREX_GROUP);
        *self.tree.surface_mut(group) = Surface::Symbol(group_sym);
        let inner = self.parse_or()?;
        self.tree.reparent(inner, group);
        self.expect(b'>')?;
        Ok(group)
    }

    /// Parse walk: '%' factor
    fn parse_walk(&mut self) -> Result<NodeId, String> {
        self.expect(b'%')?;
        let walk = self.tree.new_root(base_defs::SEMTREX_WALK);
        let inner = self.parse_factor()?;
        self.tree.reparent(inner, walk);
        Ok(walk)
    }

    /// Parse not: '~' factor
    fn parse_not(&mut self) -> Result<NodeId, String> {
        self.expect(b'~')?;
        let not = self.tree.new_root(base_defs::SEMTREX_NOT);
        let inner = self.parse_factor()?;
        self.tree.reparent(inner, not);
        Ok(not)
    }

    /// Parse descend: '/' expr (another slash means descend into children)
    fn parse_descend(&mut self) -> Result<NodeId, String> {
        self.expect(b'/')?;
        let desc = self.tree.new_root(base_defs::SEMTREX_DESCEND);
        let inner = self.parse_or()?;
        self.tree.reparent(inner, desc);
        Ok(desc)
    }

    /// Parse any: '.' with optional children
    fn parse_any(&mut self) -> Result<NodeId, String> {
        self.expect(b'.')?;
        let any = self.tree.new_root(base_defs::SEMTREX_SYMBOL_ANY);

        // Check for children via slash
        if self.peek() == Some(b'/') && self.pos + 1 < self.input.len() {
            let next = self.input[self.pos + 1];
            if next == b'(' || Self::is_label_char(next) || next == b'.' || next == b'<'
                || next == b'%' || next == b'~' || next == b'!' || next == b'{' || next == b'/' {
                self.advance(); // consume '/'
                let child = self.parse_children_body()?;
                self.tree.reparent(child, any);
            }
        }

        Ok(any)
    }

    /// Parse '!' prefixed atom (either !LABEL or !{set})
    fn parse_negated(&mut self) -> Result<NodeId, String> {
        self.advance(); // consume '!'

        if self.peek() == Some(b'{') {
            // !{set}
            self.parse_symbol_set(true)
        } else {
            // !LABEL - negated symbol literal
            let label = self.read_label()?;

            // Check if this is a value literal: LABEL != value
            // But since we already consumed '!', we need to check for '='
            if self.peek() == Some(b'=') {
                // This is LABEL!= (value not equal)
                self.advance(); // consume '='
                return self.parse_value_literal_body(&label, true);
            }

            let sym = self.resolve_symbol(&label)?;
            let node = self.tree.new_root(base_defs::SEMTREX_SYMBOL_LITERAL_NOT);
            self.tree.new_symbol(node, base_defs::SEMTREX_SYMBOL, sym);

            // Check for children via slash
            self.try_parse_children(node)?;
            Ok(node)
        }
    }

    /// Parse symbol set: '{' LABEL (',' LABEL)* '}'
    fn parse_symbol_set(&mut self, is_not: bool) -> Result<NodeId, String> {
        self.expect(b'{')?;
        let sym = if is_not { base_defs::SEMTREX_SYMBOL_LITERAL_NOT } else { base_defs::SEMTREX_SYMBOL_LITERAL };
        let node = self.tree.new_root(sym);
        let set = self.tree.new_child(node, base_defs::SEMTREX_SYMBOL_SET);

        let first_label = self.read_label()?;
        let first_sym = self.resolve_symbol(&first_label)?;
        self.tree.new_symbol(set, base_defs::SEMTREX_SYMBOL, first_sym);

        while self.peek() == Some(b',') {
            self.advance();
            let label = self.read_label()?;
            let s = self.resolve_symbol(&label)?;
            self.tree.new_symbol(set, base_defs::SEMTREX_SYMBOL, s);
        }

        self.expect(b'}')?;
        Ok(node)
    }

    /// Parse something starting with a label: could be symbol literal or value literal
    fn parse_label_or_value(&mut self) -> Result<NodeId, String> {
        let label = self.read_label()?;

        // Check for value literal: LABEL= or LABEL!=
        if self.peek() == Some(b'=') {
            self.advance(); // consume '='
            return self.parse_value_literal_body(&label, false);
        }
        if self.peek() == Some(b'!') && self.pos + 1 < self.input.len() && self.input[self.pos + 1] == b'=' {
            self.advance(); // consume '!'
            self.advance(); // consume '='
            return self.parse_value_literal_body(&label, true);
        }

        // Symbol literal
        let sym = self.resolve_symbol(&label)?;
        let node = self.tree.new_root(base_defs::SEMTREX_SYMBOL_LITERAL);
        self.tree.new_symbol(node, base_defs::SEMTREX_SYMBOL, sym);

        // Check for children via slash
        self.try_parse_children(node)?;
        Ok(node)
    }

    /// After seeing LABEL= or LABEL!=, parse the value part
    fn parse_value_literal_body(&mut self, symbol_name: &str, is_not: bool) -> Result<NodeId, String> {
        let sym = if is_not { base_defs::SEMTREX_VALUE_LITERAL_NOT } else { base_defs::SEMTREX_VALUE_LITERAL };
        let resolve_sym = self.resolve_symbol(symbol_name)?;

        // Check for value set: {val, val, ...}
        if self.peek() == Some(b'{') {
            self.advance(); // consume '{'
            let node = self.tree.new_root(sym);
            let set = self.tree.new_child(node, base_defs::SEMTREX_VALUE_SET);

            let val = self.parse_value()?;
            self.add_typed_value(set, resolve_sym, &val);

            while self.peek() == Some(b',') {
                self.advance();
                let val = self.parse_value()?;
                self.add_typed_value(set, resolve_sym, &val);
            }

            self.expect(b'}')?;
            return Ok(node);
        }

        // Single value
        let val = self.parse_value()?;
        let node = self.tree.new_root(sym);
        self.add_typed_value(node, resolve_sym, &val);

        Ok(node)
    }

    /// Parse a value: 'c', "string", float, or integer
    fn parse_value(&mut self) -> Result<ParsedValue, String> {
        match self.peek() {
            Some(b'\'') => {
                self.advance(); // consume opening quote
                let c = self.advance().ok_or("Expected char value")?;
                self.expect(b'\'')?;
                Ok(ParsedValue::Char(c))
            }
            Some(b'"') => {
                self.advance(); // consume opening quote
                let start = self.pos;
                while self.pos < self.input.len() && self.input[self.pos] != b'"' {
                    self.pos += 1;
                }
                let s = String::from_utf8_lossy(&self.input[start..self.pos]).to_string();
                self.expect(b'"')?;
                Ok(ParsedValue::Str(s))
            }
            Some(c) if c.is_ascii_digit() || c == b'-' => {
                let start = self.pos;
                if c == b'-' { self.pos += 1; }
                while self.pos < self.input.len() && self.input[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
                // Check for float
                if self.pos < self.input.len() && self.input[self.pos] == b'.' {
                    self.pos += 1;
                    while self.pos < self.input.len() && self.input[self.pos].is_ascii_digit() {
                        self.pos += 1;
                    }
                    let s = String::from_utf8_lossy(&self.input[start..self.pos]).to_string();
                    let f: f32 = s.parse().map_err(|e| format!("Invalid float: {}", e))?;
                    Ok(ParsedValue::Float(f))
                } else {
                    let s = String::from_utf8_lossy(&self.input[start..self.pos]).to_string();
                    let n: i32 = s.parse().map_err(|e| format!("Invalid integer: {}", e))?;
                    Ok(ParsedValue::Int(n))
                }
            }
            Some(c) => Err(format!("Expected value, got '{}' at pos {}", c as char, self.pos)),
            None => Err("Expected value but hit end of input".into()),
        }
    }

    fn add_typed_value(&mut self, parent: NodeId, sym: SemanticID, val: &ParsedValue) {
        match val {
            ParsedValue::Char(c) => { self.tree.new_char(parent, sym, *c); }
            ParsedValue::Str(s) => { self.tree.new_str(parent, sym, s); }
            ParsedValue::Int(n) => { self.tree.new_int(parent, sym, *n); }
            ParsedValue::Float(f) => { self.tree.new_float(parent, sym, *f); }
        }
    }

    /// Try to parse children after a symbol literal (via '/')
    fn try_parse_children(&mut self, node: NodeId) -> Result<(), String> {
        if self.peek() == Some(b'/') && self.pos + 1 < self.input.len() {
            let next = self.input[self.pos + 1];
            if next == b'(' || Self::is_label_char(next) || next == b'.' || next == b'<'
                || next == b'%' || next == b'~' || next == b'!' || next == b'{' || next == b'/' {
                self.advance(); // consume '/'
                let child = self.parse_children_body()?;
                self.tree.reparent(child, node);
            }
        }
        Ok(())
    }

    /// Parse the body after a '/' for children.
    /// With parens: full expression. Without parens: single factor only.
    fn parse_children_body(&mut self) -> Result<NodeId, String> {
        // A parenthesized child list is a factor too, so a quantifier after
        // it binds to the children: `/A/(B)+` is A with one-or-more B
        // children, as in C and ceptr-js (not one-or-more A).
        self.parse_factor()
    }
}

enum ParsedValue {
    Char(u8),
    Str(String),
    Int(i32),
    Float(f32),
}
