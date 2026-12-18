// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The facts that follow from a key's canonical texts.
use crate::value::*;

fn printed(x: &Value) -> String {
    match x.items() {
        [op, a] if op.text() == "not" => format!("(not {})", printed(a)),
        [op, a, b] if ["and", "or"].contains(&op.text()) => format!("({} {} {})", printed(a), op.text(), printed(b)),
        _ if x.text().bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_') => x.text().into(),
        _ => "".into(),
    }
}

fn number(text: &str) -> Value {
    text.split([',', ')']).next().unwrap().parse().map_or(Null, Number)
}

/// The first fact that the texts give otherwise. A judge's own key has its Judge alone.
pub fn odd(facts: &Value, model: &str, block: &str, par: &str) -> Option<&'static str> {
    let fields = |text| Vec::from_iter(str::lines(text).filter_map(|x| x.strip_prefix("  ")?.split_once(" = ")));
    let items = fields(block);
    let value = |name: &str| items.iter().find(|x| x.0 == name).map_or("", |x| x.1);
    let kind = |name: &str| value(name).split('(').next().unwrap();
    let of = |kinds: &'static str| items.iter().filter(move |x| x.1.split('(').next() == Some(kinds));
    let own = of("Judge").count() == 1 && items.iter().filter(|x| x.1.starts_with(char::is_uppercase)).count() == 1;
    let field = |x: &'_ str, key: &str| [format!("({key} = "), format!(", {key} = ")].iter().find_map(|y| Some(x.split_once(y)?.1.to_string()));
    let size = |kind, key, none| of(kind).next().and_then(|x| field(x.1, key)).map_or(Number(none), |x| number(&x));
    let shown = Vec::from_iter(value("reveal").trim_matches(['[', ']']).split(", ").filter(|x| !x.is_empty()));
    let apart = value("flag").split(['(', ')', ' ']).any(|x| kind(x) == "Judge");
    let piece = shown.iter().find(|x| kind(x) == "Piece");
    let bits = shown.iter().filter(|x| **x != "flag" && !["Scored", "Piece", ["Judge", ""][own as usize]].contains(&kind(x)));
    let bits = bits.chain((shown.contains(&"flag") && !apart).then_some(&"policy")).chain(piece);
    let told = &facts["bits"].items()[..facts["bits"].len().saturating_sub(own as usize)];
    let levels = |key| of("Scored").next().and_then(|x| field(x.1, key)).map(|x| x.split(']').next().unwrap().split(',').count());
    let grades = levels("sum_levels").zip(levels("outlier_levels"));
    let grades = grades.map_or(1 << 20, |(a, b)| (0..42).filter(|i| i % 7 < a && i / 7 % 3 < b).map(|i| 1 << i).sum());
    let usual = [1 << 20, (1 << 42) - 1].contains(&grades) && (grades == 1 << 20 || facts["hottest"].number() >= Some(256));
    let rows = ["most", "extra", "ahead"].iter().filter_map(|x| facts[*x].number::<i64>()).sum::<i64>();
    let judges = || of("Judge").filter(|_| !own);
    [
        ("bits", told.iter().map(Value::text).eq(bits.copied()) && (own || piece.is_some())),
        ("policy", if apart && shown.contains(&"flag") { printed(&facts["policy"]) == value("flag") } else { !facts.has("policy") }),
        ("judges", facts["judges"].entries().len() == judges().count() && judges().all(|x| Some(&facts["judges"][x.0]) == field(x.1, "max_input").map(|x| number(&x)).as_ref())),
        ("judge", facts["judge"] == if own { size("Judge", "prompt_length", 0) } else { Number(0) }),
        ("extra", facts["extra"] == if own { size("Judge", "question_length", 0) } else { size("Question", "length", 1) }),
        ("ahead", facts["ahead"] == size("Classifier", "prompt_length", 0)),
        ("most", own || field(par, "length").is_some_and(|x| number(&x) == Number(rows))),
        ("slots", field(par, "slots").is_some_and(|x| number(&x) == facts["slots"])),
        ("spans", (facts["spans"] == Number(1)) == par.contains("\n  batching = whole")),
        ("far", facts.has("far") == par.contains(", program, ")),
        ("start", facts["start"] == number(value("start_token"))),
        ("vocabulary", fields(model).iter().filter(|x| x.0 == "vocab").all(|x| facts["vocabulary"] == number(x.1))),
        ("hottest", facts["hottest"] == size("Scored", "max_temperature", 0)),
        ("grades", facts["grades"] == Number(grades) && (usual || facts["score"] == Number(0))),
    ]
    .iter()
    .find_map(|x| (!x.1).then_some(x.0))
}

#[test]
fn one_value_prints_a_flag() {
    let all = [r#"["or", "a", "j"]"#, r#""(a or j)""#, r#"["a or", "j"]"#, r#"["or", "a", "j", "j"]"#];
    assert_eq!(all.map(|x| printed(&Value::read(x).unwrap()) == "(a or j)"), [true, false, false, false]);
}
