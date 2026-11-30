//! Mirrors `Agda.Interaction.JSON`.
//!
//! Upstream this module is a thin layer over `Data.Aeson`: a `Value` type, an
//! `EncodeTCM` class and the `obj`/`kind`/`.=` helpers that the JSON frontend
//! is written in terms of.  Here [`Value`] *is* the JSON value type (there is
//! no `aeson` to re-export) and the helpers are the same.
//!
//! # Deviation from the Haskell original
//!
//! * `EncodeTCM`, the monadic half of the class, is not ported: every one of
//!   its interesting instances renders internal syntax through `prettyTCM`,
//!   which needs the type checker.  What is ported is the pure `ToJSON` half,
//!   as the [`ToJson`] trait, plus the encoders in
//!   [`crate::interaction::json_top`] for the responses that do not need a
//!   type checker.
//! * Objects are *built* in the order the Haskell source lists the fields,
//!   and [`Value::encode`] keeps that order; what the JSON frontend prints is
//!   [`Value::encode_aeson`], sorted by key, as `aeson`'s `encode` writes: its
//!   `KeyMap` is an ordered `Map Key` (the default `ordered-keymap` build),
//!   so a `Status` prints `{"checked":…,"showImplicitArguments":…}` whatever
//!   order `object [...]` listed them in (`test/interaction/ParenJSON`).
//! * No `serde`.  The encoder is 60 lines and adding a dependency to make it
//!   50 is not a trade worth making for a module this small.

use std::fmt::Write as _;

/// A JSON value.  `Data.Aeson.Value`.
#[derive(Clone, PartialEq, Debug)]
pub enum Value {
    Null,
    Bool(bool),
    /// JSON numbers.  Agda only ever emits integers here.
    Number(i64),
    String(String),
    Array(Vec<Value>),
    /// An object, in insertion order.
    Object(Vec<(String, Value)>),
}

impl Value {
    /// `toJSON` for anything with a `Display`-shaped rendering; used for the
    /// many `toJSON = encodeShow` instances.
    pub fn show(x: impl std::fmt::Display) -> Value {
        Value::String(x.to_string())
    }

    /// `encode`: the compact JSON rendering.
    pub fn encode(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }

    /// `Data.Aeson.encode` exactly: [`Value::encode`] with every object's
    /// fields sorted by key, which is the order `aeson`'s `KeyMap` (an
    /// ordered `Map Key`) writes them in.  What the JSON frontend prints.
    pub fn encode_aeson(&self) -> String {
        self.sorted().encode()
    }

    /// This value with every object's fields sorted by key.  A worklist, not
    /// recursion: a value nests as deep as the response it encodes.
    fn sorted(&self) -> Value {
        // Post-order over the tree: each frame is a value and, once its
        // children are done, they are popped off `done`.
        enum Frame<'a> {
            Enter(&'a Value),
            Exit(&'a Value),
        }
        let mut stack = vec![Frame::Enter(self)];
        let mut done: Vec<Value> = Vec::new();
        while let Some(f) = stack.pop() {
            match f {
                Frame::Enter(v) => match v {
                    Value::Array(xs) => {
                        stack.push(Frame::Exit(v));
                        stack.extend(xs.iter().rev().map(Frame::Enter));
                    }
                    Value::Object(fs) => {
                        stack.push(Frame::Exit(v));
                        stack.extend(fs.iter().rev().map(|(_, x)| Frame::Enter(x)));
                    }
                    leaf => done.push(leaf.clone()),
                },
                Frame::Exit(v) => match v {
                    Value::Array(xs) => {
                        let kids = done.split_off(done.len() - xs.len());
                        done.push(Value::Array(kids));
                    }
                    Value::Object(fs) => {
                        let kids = done.split_off(done.len() - fs.len());
                        let mut out: Vec<(String, Value)> =
                            fs.iter().map(|(k, _)| k.clone()).zip(kids).collect();
                        out.sort_by(|a, b| a.0.cmp(&b.0));
                        done.push(Value::Object(out));
                    }
                    _ => unreachable!("only containers are exited"),
                },
            }
        }
        done.pop().expect("one value in, one value out")
    }

    fn write(&self, out: &mut String) {
        match self {
            Value::Null => out.push_str("null"),
            Value::Bool(true) => out.push_str("true"),
            Value::Bool(false) => out.push_str("false"),
            Value::Number(n) => {
                let _ = write!(out, "{n}");
            }
            Value::String(s) => encode_string(s, out),
            Value::Array(xs) => {
                out.push('[');
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    x.write(out);
                }
                out.push(']');
            }
            Value::Object(fs) => {
                out.push('{');
                for (i, (k, v)) in fs.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    encode_string(k, out);
                    out.push(':');
                    v.write(out);
                }
                out.push('}');
            }
        }
    }
}

/// `aeson`'s string escaping: the two mandatory escapes, the short forms for
/// the common control characters, and `\uXXXX` for the rest.  Non-ASCII
/// characters are emitted as UTF-8, as `aeson` does.
fn encode_string(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// The pure half of `EncodeTCM`: `ToJSON`.
pub trait ToJson {
    fn to_json(&self) -> Value;
}

impl ToJson for Value {
    fn to_json(&self) -> Value {
        self.clone()
    }
}

impl ToJson for bool {
    fn to_json(&self) -> Value {
        Value::Bool(*self)
    }
}

impl ToJson for i32 {
    fn to_json(&self) -> Value {
        Value::Number(*self as i64)
    }
}

impl ToJson for u32 {
    fn to_json(&self) -> Value {
        Value::Number(*self as i64)
    }
}

impl ToJson for String {
    fn to_json(&self) -> Value {
        Value::String(self.clone())
    }
}

impl ToJson for str {
    fn to_json(&self) -> Value {
        Value::String(self.to_string())
    }
}

impl<T: ToJson> ToJson for Vec<T> {
    fn to_json(&self) -> Value {
        Value::Array(self.iter().map(ToJson::to_json).collect())
    }
}

impl<T: ToJson> ToJson for Option<T> {
    fn to_json(&self) -> Value {
        match self {
            None => Value::Null,
            Some(x) => x.to_json(),
        }
    }
}

/// `object`.
pub fn object(fields: Vec<(&str, Value)>) -> Value {
    Value::Object(
        fields
            .into_iter()
            .map(|(k, v)| (k.to_string(), v))
            .collect(),
    )
}

/// `kind'`: an object with a leading `"kind"` field.
pub fn kind(k: &str, mut fields: Vec<(&str, Value)>) -> Value {
    let mut fs = vec![("kind", Value::String(k.to_string()))];
    fs.append(&mut fields);
    object(fs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalars_encode_as_json() {
        assert_eq!(Value::Null.encode(), "null");
        assert_eq!(Value::Bool(true).encode(), "true");
        assert_eq!(Value::Number(-3).encode(), "-3");
        assert_eq!(Value::String("a".into()).encode(), "\"a\"");
    }

    #[test]
    fn strings_are_escaped_the_way_aeson_escapes_them() {
        assert_eq!(
            Value::String("a\"b\\c\nd\te\u{1}".into()).encode(),
            r#""a\"b\\c\nd\te\u0001""#
        );
    }

    #[test]
    fn non_ascii_characters_are_emitted_as_utf8() {
        assert_eq!(Value::String("λ".into()).encode(), "\"λ\"");
    }

    #[test]
    fn objects_keep_the_order_the_fields_were_written_in() {
        let v = kind(
            "Status",
            vec![("checked", Value::Bool(false)), ("b", Value::Number(1))],
        );
        assert_eq!(v.encode(), r#"{"kind":"Status","checked":false,"b":1}"#);
    }

    /// `test/interaction/ParenJSON`'s `{"checked":false,"showImplicitArguments":…}`.
    #[test]
    fn aeson_writes_every_object_sorted_by_key() {
        let v = kind(
            "Status",
            vec![(
                "status",
                Value::Array(vec![object(vec![
                    ("z", Value::Null),
                    ("checked", Value::Bool(false)),
                ])]),
            ), ("b", Value::Number(1))],
        );
        assert_eq!(
            v.encode_aeson(),
            r#"{"b":1,"kind":"Status","status":[{"checked":false,"z":null}]}"#
        );
    }

    #[test]
    fn arrays_and_nesting_work() {
        let v = Value::Array(vec![
            Value::Number(1),
            object(vec![("x", Value::Array(vec![]))]),
        ]);
        assert_eq!(v.encode(), r#"[1,{"x":[]}]"#);
    }

    #[test]
    fn option_encodes_as_null_or_the_payload() {
        assert_eq!(None::<String>.to_json(), Value::Null);
        assert_eq!(Some("a".to_string()).to_json(), Value::String("a".into()));
    }
}
