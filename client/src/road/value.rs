// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! JSON from strangers: bad text gives None. Numbers are integers.
use std::fmt::{Display, Formatter, Result, Write};

#[derive(Clone, PartialEq, Default)]
pub enum Value {
    #[default]
    Null,
    Bool(bool),
    Number(i64),
    Text(String),
    List(Vec<Value>),
    /// The list under the key prompt or before, if it has tokens alone. Its copies share it.
    Tokens(std::rc::Rc<[u32]>),
    Object(Vec<(String, Value)>),
}
pub use Value::*;

struct Reader<'a>(&'a str);

impl Reader<'_> {
    fn eat(&mut self, word: &str) -> bool {
        self.0.trim_ascii_start().strip_prefix(word).map(|rest| self.0 = rest).is_some()
    }

    fn items<T>(&mut self, end: &str, mut item: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let mut all = vec![];
        while !self.eat(end) {
            (all.is_empty() || self.eat(",")).then_some(())?;
            all.push(item(self)?);
        }
        Some(all)
    }

    fn text(&mut self) -> Option<String> {
        let (mut units, mut rest) = (vec![], self.0.chars());
        loop {
            match rest.next()? {
                '"' => break,
                '\\' => match rest.next()? {
                    'u' => units.push((0..4).try_fold(0, |x, _| Some(16 * x + rest.next()?.to_digit(16)? as u16))?),
                    c => units.push(b"\"\\/\x08\x0c\n\r\t"["\"\\/bfnrt".find(c)?] as u16),
                },
                c => units.extend(&*c.encode_utf16(&mut [0; 2])),
            }
        }
        self.0 = rest.as_str();
        Some(String::from_utf16_lossy(&units))
    }

    fn value(&mut self, depth: usize) -> Option<Value> {
        let (rest, digits) = (self.0.trim_ascii_start(), |c: char| c == '-' || c.is_ascii_digit());
        if depth > 64 {
            None
        } else if rest.starts_with(digits) {
            self.0 = rest.trim_start_matches(digits);
            rest[..rest.len() - self.0.len()].parse().ok().map(Number)
        } else if self.eat("\"") {
            self.text().map(Text)
        } else if self.eat("[") {
            self.items("]", |rest| rest.value(depth + 1)).map(List)
        } else if self.eat("{") {
            let key = |rest: &mut Self| rest.eat("\"").then(|| rest.text())?.filter(|_| rest.eat(":"));
            let entry =
                |key: String, x: Value| if key == "prompt" || key == "before" { (key, x.packed()) } else { (key, x) };
            let all = self.items("}", |rest| Some(entry(key(rest)?, rest.value(depth + 1)?)))?;
            let once = all.len() < 256 && all.iter().all(|x| all.iter().filter(|y| y.0 == x.0).count() == 1);
            once.then_some(Object(all))
        } else {
            [Null, Bool(true), Bool(false)].into_iter().find(|x| self.eat(&x.to_string()))
        }
    }
}

impl Value {
    pub fn read(text: &str) -> Option<Value> {
        let mut rest = Reader(text);
        rest.value(0).filter(|_| rest.0.trim_ascii().is_empty())
    }

    pub fn of<const N: usize>(entries: [(&str, Value); N]) -> Value {
        Object(entries.into_iter().map(|(key, x)| (key.into(), x)).collect())
    }

    pub fn entries(&self) -> &[(String, Value)] {
        if let Object(all) = self { all } else { &[] }
    }

    pub fn items(&self) -> &[Value] {
        assert!(!matches!(self, Tokens(_)));
        if let List(all) = self { all } else { &[] }
    }

    pub fn packed(self) -> Value {
        self.numbers::<u32>().map_or(self, |all| Tokens(all.into()))
    }

    pub fn spread(&self) -> Vec<Value> {
        if let Tokens(all) = self { all.iter().map(|&x| Number(x.into())).collect() } else { self.items().into() }
    }

    pub fn len(&self) -> usize {
        if let Tokens(all) = self { all.len() } else { self.items().len() }
    }

    pub fn text(&self) -> &str {
        if let Text(text) = self { text } else { "" }
    }

    pub fn number<T: TryFrom<i64>>(&self) -> Option<T> {
        if let Number(x) = self { (*x).try_into().ok() } else { None }
    }

    pub fn numbers<T: TryFrom<i64>>(&self) -> Option<Vec<T>> {
        match self {
            List(all) => all.iter().map(Value::number).collect(),
            Tokens(all) => all.iter().map(|&x| i64::from(x).try_into().ok()).collect(),
            _ => None,
        }
    }

    pub fn has(&self, key: &str) -> bool {
        self[key] != Null
    }

    pub fn set(&mut self, key: &str, x: impl Into<Value>) {
        let Object(all) = self else { panic!("an object is wanted") };
        match all.iter_mut().find(|entry| entry.0 == key) {
            Some(entry) => entry.1 = x.into(),
            None => all.push((key.into(), x.into())),
        }
    }
}

impl std::ops::Index<&str> for Value {
    type Output = Value;
    fn index(&self, key: &str) -> &Value {
        self.entries().iter().find(|x| x.0 == key).map_or(&Null, |x| &x.1)
    }
}

impl<T: AsRef<str>> From<T> for Value {
    fn from(text: T) -> Value {
        Text(text.as_ref().into())
    }
}

impl<T: TryInto<i64>> FromIterator<T> for Value {
    fn from_iter<I: IntoIterator<Item = T>>(numbers: I) -> Value {
        List(numbers.into_iter().map(|x| x.try_into().map_or(Null, Number)).collect())
    }
}

/// As Python's json.dumps, but other letters than ASCII stay as they are.
impl Display for Value {
    fn fmt(&self, f: &mut Formatter) -> Result {
        let comma = |i| if i > 0 { ", " } else { "" };
        match self {
            Null => f.write_str("null"),
            Bool(x) => x.fmt(f),
            Number(x) => x.fmt(f),
            Text(text) => {
                f.write_char('"')?;
                for c in text.chars() {
                    match c {
                        '"' | '\\' => write!(f, "\\{c}")?,
                        '\n' => f.write_str("\\n")?,
                        _ if c.is_control() => write!(f, "\\u{:04x}", c as u32)?,
                        _ => f.write_char(c)?,
                    }
                }
                f.write_char('"')
            }
            List(all) => {
                f.write_char('[')?;
                all.iter().enumerate().try_for_each(|(i, x)| write!(f, "{}{x}", comma(i)))?;
                f.write_char(']')
            }
            Tokens(_) => List(self.spread()).fmt(f),
            Object(all) => {
                f.write_char('{')?;
                all.iter()
                    .enumerate()
                    .try_for_each(|(i, x)| write!(f, "{}{}: {}", comma(i), Value::from(&x.0), x.1))?;
                f.write_char('}')
            }
        }
    }
}
