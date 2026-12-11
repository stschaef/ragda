//! Mirrors `Agda.Interaction.Highlighting.JSON`.
//!
//! Precise syntax highlighting, as JSON.

use crate::interaction::base::{HighlightingMethod, ModuleToSource};
use crate::interaction::highlighting::common::{choose_highlighting_method, to_atoms};
use crate::interaction::highlighting::precise::{Aspects, HighlightingInfo, TokenBased};
use crate::interaction::json::{object, ToJson, Value};
use crate::interaction::response::RemoveTokenBasedHighlighting;
use agda_utils::range::Range;

impl ToJson for TokenBased {
    fn to_json(&self) -> Value {
        Value::String(
            match self {
                TokenBased::TokenBased => "TokenBased",
                TokenBased::NotOnlyTokenBased => "NotOnlyTokenBased",
            }
            .to_string(),
        )
    }
}

/// `showAspects`: one entry of a highlighting map, as JSON.
pub fn show_aspects(mod_file: &ModuleToSource, range: &Range, aspect: &Aspects) -> Value {
    // `topLevelModuleFilePath` is total here (see `ModuleToSource`); a
    // definition site in a module we have no path for becomes `null`, which
    // is the same shape the `Nothing` case produces.
    let def_site = aspect.definition_site.as_ref().and_then(|d| {
        let f = mod_file.top_level_module_file_path(&d.module)?;
        Some(object(vec![
            ("filepath", Value::String(f.as_str().to_string())),
            ("position", Value::Number(i64::from(d.pos))),
        ]))
    });
    object(vec![
        (
            "range",
            Value::Array(vec![
                Value::Number(range.from),
                Value::Number(range.to),
            ]),
        ),
        (
            "atoms",
            Value::Array(to_atoms(aspect).into_iter().map(Value::String).collect()),
        ),
        ("tokenBased", aspect.token_based.to_json()),
        ("note", Value::String(aspect.note.clone())),
        ("definitionSite", def_site.to_json()),
    ])
}

/// What [`jsonify_highlighting_info`] decided to do with the information.
///
/// # Deviation from the Haskell original
///
/// As for the Emacs backend: upstream writes the temporary file itself, this
/// port returns the decision so that the encoding stays pure and testable.
/// See [`crate::interaction::highlighting::emacs::LispifiedHighlighting`].
#[derive(Clone, Debug)]
pub enum JsonifiedHighlighting {
    /// `{"kind":"HighlightingInfo","direct":true,"info":<info>}`.
    Direct(Value),
    /// Write `payload` to a temporary file and send
    /// `{"kind":"HighlightingInfo","direct":false,"filepath":"<path>"}`.
    Indirect { payload: String },
}

/// `jsonifyHighlightingInfo`.
pub fn jsonify_highlighting_info(
    info: &HighlightingInfo,
    remove: RemoveTokenBasedHighlighting,
    method: HighlightingMethod,
    mod_file: &ModuleToSource,
) -> JsonifiedHighlighting {
    let result = object(vec![
        (
            "remove",
            Value::Bool(matches!(
                remove,
                RemoveTokenBasedHighlighting::RemoveHighlighting
            )),
        ),
        (
            "payload",
            Value::Array(
                info.to_list()
                    .iter()
                    .map(|(r, m)| show_aspects(mod_file, r, m))
                    .collect(),
            ),
        ),
    ]);
    match choose_highlighting_method(info, method) {
        HighlightingMethod::Direct => JsonifiedHighlighting::Direct(object(vec![
            ("kind", Value::String("HighlightingInfo".into())),
            ("direct", Value::Bool(true)),
            ("info", result),
        ])),
        // `writeToTempFile (BS.unpack (encode result))`: `aeson`'s `encode`
        // (fields sorted by key), its UTF-8 bytes unpacked one `Char` each
        // (`Data.ByteString.Lazy.Char8`), and those written as UTF-8
        // (`hSetEncoding handle utf8`): a character outside ASCII is written
        // as its bytes' Latin-1 characters, each encoded again.
        HighlightingMethod::Indirect => JsonifiedHighlighting::Indirect {
            payload: result.encode_aeson().bytes().map(char::from).collect(),
        },
    }
}

/// The value that names the temporary file written for the `Indirect` case.
pub fn indirect_highlighting_value(path: &str) -> Value {
    object(vec![
        ("kind", Value::String("HighlightingInfo".into())),
        ("direct", Value::Bool(false)),
        ("filepath", Value::String(path.to_string())),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use agda_syntax::common::aspect::{Aspect, DefinitionSite};
    use agda_syntax::top_level_module_name::boot::{ModuleNameHash, TopLevelModuleName};
    use agda_utils::file_name::AbsolutePath;
    use agda_utils::interner::intern;
    use agda_utils::range::Ranges;

    fn one(rs: &[(i64, i64)], m: Aspects) -> HighlightingInfo {
        HighlightingInfo::singleton(
            &Ranges::from_vec(rs.iter().map(|&(f, t)| Range { from: f, to: t }).collect())
                .unwrap(),
            m,
        )
    }

    #[test]
    fn an_entry_has_the_five_documented_fields_in_order() {
        let v = show_aspects(
            &ModuleToSource::new(),
            &Range { from: 1, to: 4 },
            &Aspects::of_aspect(Aspect::Keyword),
        );
        assert_eq!(
            v.encode(),
            r#"{"range":[1,4],"atoms":["keyword"],"tokenBased":"TokenBased","note":"","definitionSite":null}"#
        );
    }

    #[test]
    fn a_definition_site_is_an_object_of_filepath_and_position() {
        let m0 = TopLevelModuleName {
            range: (),
            id: ModuleNameHash(0),
            parts: agda_utils::list1::List1::singleton(intern("M")),
            inferred: false,
        };
        let mut m = Aspects::of_aspect(Aspect::Keyword);
        m.definition_site = Some(DefinitionSite {
            module: m0.clone(),
            pos: 17,
            here: false,
            anchor: None,
        });
        let mut m2s = ModuleToSource::new();
        m2s.insert(m0, AbsolutePath::from_absolute("/tmp/M.agda"));
        let v = show_aspects(&m2s, &Range { from: 1, to: 4 }, &m);
        assert!(v
            .encode()
            .contains(r#""definitionSite":{"filepath":"/tmp/M.agda","position":17}"#));
    }

    #[test]
    fn direct_highlighting_wraps_the_payload_in_a_kind_object() {
        let r = jsonify_highlighting_info(
            &one(&[(1, 4)], Aspects::of_aspect(Aspect::Keyword)),
            RemoveTokenBasedHighlighting::RemoveHighlighting,
            HighlightingMethod::Direct,
            &ModuleToSource::new(),
        );
        let JsonifiedHighlighting::Direct(v) = r else {
            panic!("expected Direct")
        };
        let s = v.encode();
        assert!(s.starts_with(r#"{"kind":"HighlightingInfo","direct":true,"info":{"remove":true,"payload":["#));
    }

    #[test]
    fn indirect_highlighting_hands_back_the_payload_to_write() {
        let r = jsonify_highlighting_info(
            &one(&[(1, 4)], Aspects::of_aspect(Aspect::Keyword)),
            RemoveTokenBasedHighlighting::KeepHighlighting,
            HighlightingMethod::Indirect,
            &ModuleToSource::new(),
        );
        let JsonifiedHighlighting::Indirect { payload } = r else {
            panic!("expected Indirect")
        };
        // Sorted by key, as `aeson`'s `encode` writes the file.
        assert!(payload.starts_with(r#"{"payload":[{"atoms":["keyword"],"#));
        assert!(payload.ends_with(r#"],"remove":false}"#));
        assert_eq!(
            indirect_highlighting_value("/tmp/x").encode(),
            r#"{"kind":"HighlightingInfo","direct":false,"filepath":"/tmp/x"}"#
        );
    }

    #[test]
    fn token_based_encodes_as_its_constructor_name() {
        assert_eq!(TokenBased::TokenBased.to_json().encode(), "\"TokenBased\"");
        assert_eq!(
            TokenBased::NotOnlyTokenBased.to_json().encode(),
            "\"NotOnlyTokenBased\""
        );
    }
}
