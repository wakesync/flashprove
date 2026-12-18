// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! As much JSON as a program needs. Strings are kept as written, and keys may have no escapes.

use crate::field::{F, Field};
use std::ops::Index;
use std::str::FromStr;

#[derive(PartialEq)]
pub enum Json {
    /// A number, true, false or null.
    Word(&'static str),
    Text(&'static str),
    List(Vec<Json>),
    Object(Vec<(&'static str, Json)>),
}

fn eat(rest: &mut &'static str, mark: char) -> bool {
    *rest = rest.trim_ascii_start();
    rest.strip_prefix(mark).map(|after| *rest = after).is_some()
}

fn take_until(rest: &mut &'static str, stop: impl FnMut(u8) -> bool) -> &'static str {
    let taken;
    (taken, *rest) = rest.split_at(rest.bytes().position(stop).unwrap_or(rest.len()));
    taken
}

fn sequence<T>(rest: &mut &'static str, close: char, item: impl Fn(&mut &'static str) -> T) -> Vec<T> {
    let mut items = Vec::new();
    while !eat(rest, close) {
        ensure!(items.is_empty() || eat(rest, ','), "bad JSON");
        items.push(item(rest));
    }
    items
}

fn member(rest: &mut &'static str, depth: usize) -> (&'static str, Json) {
    let key = value(rest, depth).plain_text();
    ensure!(eat(rest, ':'), "bad JSON");
    (key, value(rest, depth))
}

fn value(rest: &mut &'static str, depth: usize) -> Json {
    ensure!(depth < 64, "the JSON is nested too deeply");
    if eat(rest, '[') {
        Json::List(sequence(rest, ']', |rest| value(rest, depth + 1)))
    } else if eat(rest, '{') {
        let members = sequence(rest, '}', |rest| member(rest, depth + 1));
        for (i, (key, _)) in members.iter().enumerate() {
            ensure!(members[..i].iter().all(|(earlier, _)| earlier != key), "{key:?} is given twice");
        }
        Json::Object(members)
    } else if eat(rest, '"') {
        let mut escaped = false;
        let text = take_until(rest, |byte| {
            let end = byte == b'"' && !escaped;
            escaped = byte == b'\\' && !escaped;
            end
        });
        ensure!(eat(rest, '"'), "bad JSON");
        Json::Text(text)
    } else {
        let word = take_until(rest, |byte| !byte.is_ascii_alphanumeric() && !b"+-.".contains(&byte));
        ensure!(!word.is_empty(), "bad JSON");
        Json::Word(word)
    }
}

/// Whether it is one of these words, which have spaces between them.
pub fn is_among(word: &str, words: &str) -> bool {
    words.as_bytes().split(|&byte| byte == b' ').any(|other| other == word.as_bytes())
}

impl Json {
    pub fn parse(mut text: &'static str) -> Json {
        let json = value(&mut text, 0);
        ensure!(text.trim_ascii().is_empty(), "bad JSON");
        json
    }

    pub fn members(&self) -> &[(&'static str, Json)] {
        let Json::Object(members) = self else { reject!("an object was expected") };
        members
    }

    pub fn get(&self, key: &str) -> Option<&Json> {
        self.members().iter().find(|member| member.0 == key).map(|member| &member.1)
    }

    /// A member of an object, or the value itself if it is no object.
    pub fn get_or_self(&self, key: &str) -> &Json {
        if let Json::Object(_) = self { &self[key] } else { self }
    }

    pub fn take(&mut self, key: &str) -> Option<Json> {
        let Json::Object(members) = self else { reject!("an object was expected") };
        members.iter().position(|member| member.0 == key).map(|i| members.remove(i).1)
    }

    /// Refuses all other keys, so that nothing in a program is passed over in silence.
    pub fn only(&self, keys: &str) -> &Json {
        for (key, _) in self.members() {
            ensure!(is_among(key, keys), "unknown key {key:?}");
        }
        self
    }

    pub fn list(&self) -> &[Json] {
        let Json::List(items) = self else { reject!("a list was expected") };
        items
    }

    pub fn text(&self) -> &'static str {
        let Json::Text(text) = self else { reject!("a string was expected") };
        text
    }

    pub fn plain_text(&self) -> &'static str {
        ensure!(!self.text().contains('\\'), "{} has an escape", self.text());
        self.text()
    }

    pub fn bytes(&self) -> Vec<u8> {
        let text = self.text();
        ensure!(text.len().is_multiple_of(2) && text.bytes().all(|x| x.is_ascii_hexdigit()), "hex was expected");
        (0..text.len() / 2).map(|i| u8::from_str_radix(&text[2 * i..][..2], 16).unwrap()).collect()
    }

    fn written(&self) -> &'static str {
        match self {
            Json::Word(word) => word,
            Json::Text(text) if text.bytes().all(|byte| byte.is_ascii_digit() || byte == b'-') => text,
            _ => reject!("a number, true or false was expected"),
        }
    }

    pub fn to<T: FromStr>(&self) -> T {
        self.written().parse().unwrap_or_else(|_| reject!("{} is not allowed here", self.written()))
    }

    pub fn size(&self) -> usize {
        self.to()
    }

    pub fn or<T: FromStr>(&self, key: &str, default: T) -> T {
        self.get(key).map_or(default, Json::to)
    }

    /// An integer of any size, as an element.
    pub fn element<T: Field>(&self) -> T {
        if let Some(x) = T::named(self) {
            return x;
        }
        let word = self.written();
        let digits = word.strip_prefix('-').unwrap_or(word);
        ensure!(!digits.is_empty() && digits.bytes().all(|byte| byte.is_ascii_digit()), "{word} is not an integer");
        let x = digits.bytes().fold(T::ZERO, |x, digit| x * F(10).into() + F((digit - b'0') as u128).into());
        if digits == word { x } else { T::ZERO - x }
    }

    /// Visits every string that is not a key.
    pub fn strings(&self, visit: &mut impl FnMut(&'static str)) {
        match self {
            Json::Word(_) => {}
            Json::Text(text) => visit(text),
            Json::List(items) => items.iter().for_each(|item| item.strings(visit)),
            Json::Object(members) => members.iter().for_each(|member| member.1.strings(visit)),
        }
    }
}

/// Without spaces.
impl std::fmt::Display for Json {
    fn fmt(&self, out: &mut std::fmt::Formatter) -> std::fmt::Result {
        let joined = |items: Vec<String>| items.join(",");
        match self {
            Json::Word(word) => write!(out, "{word}"),
            Json::Text(text) => write!(out, "\"{text}\""),
            Json::List(items) => write!(out, "[{}]", joined(items.iter().map(Json::to_string).collect())),
            Json::Object(all) => {
                write!(out, "{{{}}}", joined(all.iter().map(|(key, x)| format!("\"{key}\":{x}")).collect()))
            }
        }
    }
}

impl Index<&str> for Json {
    type Output = Json;
    fn index(&self, key: &str) -> &Json {
        self.get(key).unwrap_or_else(|| reject!("{key:?} is missing"))
    }
}
