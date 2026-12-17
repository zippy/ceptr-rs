//! Shared cross-implementation capture vectors. The same JSON file lives in
//! ceptr-js (test/vectors/semtrex-captures.json); both must pass it unchanged.

use ceptr_semtrex::{matcher, parser::parse_semtrex, MatchGroup};
use ceptr_tree::semantic::{SemanticID, SEM_TYPE_SYMBOL};
use ceptr_tree::{NodeId, Tree};
use serde_json::{json, Value};

const VECTORS: &str = include_str!("vectors/semtrex-captures.json");

fn sym_id(names: &[String], name: &str) -> Option<SemanticID> {
    names.iter().position(|n| n == name).map(|i| SemanticID {
        context: 99,
        semtype: SEM_TYPE_SYMBOL,
        id: 1000 + i as u16,
    })
}

fn build(t: &mut Tree, names: &[String], text: &str) -> NodeId {
    let toks: Vec<String> = text
        .replace('(', " ( ")
        .replace(')', " ) ")
        .split_whitespace()
        .map(String::from)
        .collect();
    let mut i = 0;
    fn node(
        t: &mut Tree,
        names: &[String],
        toks: &[String],
        i: &mut usize,
        parent: Option<NodeId>,
    ) -> NodeId {
        assert_eq!(toks[*i], "(");
        *i += 1;
        let s = sym_id(names, &toks[*i]).unwrap_or_else(|| panic!("unknown symbol {}", toks[*i]));
        *i += 1;
        let n = match parent {
            Some(p) => t.new_child(p, s),
            None => t.new_root(s),
        };
        while toks[*i] != ")" {
            node(t, names, toks, i, Some(n));
        }
        *i += 1;
        n
    }
    node(t, names, &toks, &mut i, None)
}

fn conv(names: &[String], g: &MatchGroup) -> Value {
    let name = names
        .iter()
        .find(|n| sym_id(names, n) == Some(g.symbol))
        .cloned()
        .unwrap_or_default();
    json!({"symbol": name, "path": g.path, "siblings": g.sibling_count,
           "children": g.children.iter().map(|c| conv(names, c)).collect::<Vec<_>>()})
}

pub fn run(v: &Value, names: &[String]) -> Value {
    let mut st = Tree::new();
    let resolve = |n: &str| sym_id(names, n);
    let sroot = parse_semtrex(&mut st, v["pattern"].as_str().unwrap(), &resolve).expect("parse");
    let mut dt = Tree::new();
    let mut root = build(&mut dt, names, v["tree"].as_str().unwrap());
    if let Some(sub) = v.get("subtree").and_then(|s| s.as_array()) {
        for i in sub {
            root = dt.child(root, i.as_u64().unwrap() as usize);
        }
    }
    match matcher::t_matchr(&st, sroot, &dt, root) {
        Some(r) => {
            json!({"match": true, "captures": r.groups.iter().map(|g| conv(names, g)).collect::<Vec<_>>()})
        }
        None => json!({"match": false, "captures": []}),
    }
}

#[test]
fn shared_semtrex_capture_vectors() {
    let file: Value = serde_json::from_str(VECTORS).unwrap();
    let names: Vec<String> = file["symbols"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s.as_str().unwrap().to_string())
        .collect();
    let mut failures = vec![];
    for v in file["vectors"].as_array().unwrap() {
        let got = run(v, &names);
        let want = json!({"match": v["match"], "captures": v["captures"]});
        if got != want {
            failures.push(format!(
                "{} {}\n  want {}\n  got  {}",
                v["name"], v["pattern"], want, got
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "{} vector(s) differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// `VECTOR_DUMP_IN=<json> VECTOR_DUMP_OUT=<json> cargo test -p ceptr-semtrex --test semtrex_vectors dump`
/// writes this implementation's results for every vector (used to build the comparison table).
#[test]
fn dump() {
    let (Ok(inp), Ok(out)) = (
        std::env::var("VECTOR_DUMP_IN"),
        std::env::var("VECTOR_DUMP_OUT"),
    ) else {
        return;
    };
    let file: Value = serde_json::from_str(&std::fs::read_to_string(inp).unwrap()).unwrap();
    let names: Vec<String> = file["symbols"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s.as_str().unwrap().to_string())
        .collect();
    let mut res = serde_json::Map::new();
    for v in file["vectors"].as_array().unwrap() {
        let r = std::panic::catch_unwind(|| run(v, &names))
            .unwrap_or_else(|_| json!({"error": "panic"}));
        res.insert(v["name"].as_str().unwrap().to_string(), r);
    }
    std::fs::write(
        out,
        serde_json::to_string_pretty(&Value::Object(res)).unwrap(),
    )
    .unwrap();
}
