//! Mirrors `Agda.Interaction.Highlighting.Emacs`.
//!
//! Precise syntax highlighting, as elisp.

use crate::interaction::base::{HighlightingMethod, ModuleToSource};
use crate::interaction::emacs::lisp::{quote, Lisp};
use crate::interaction::highlighting::common::{choose_highlighting_method, to_atoms};
use crate::interaction::highlighting::precise::{Aspects, HighlightingInfo, TokenBased};
use crate::interaction::response::RemoveTokenBasedHighlighting;
use agda_syntax::common::pretty::pretty_show;
use agda_utils::range::Range;

/// `showAspects`: the elisp form of one entry of a highlighting map.
///
/// The shape is `(<from> <to> (<atoms>...) [<tokenBased> [<note>
/// [<definition site>]]])`, with trailing `nil`s dropped.
pub fn show_aspects(mod_file: &ModuleToSource, r: &Range, m: &Aspects) -> Lisp<String> {
    let mut out = vec![
        Lisp::atom(r.from.to_string()),
        Lisp::atom(r.to.to_string()),
        Lisp::L(to_atoms(m).into_iter().map(Lisp::atom).collect()),
    ];
    let mut tail = vec![
        lispify_token_based(m.token_based),
        Lisp::atom(if m.note.is_empty() {
            "nil".to_string()
        } else {
            quote(&m.note)
        }),
    ];
    // `topLevelModuleFilePath` is total here (see `ModuleToSource`); a
    // definition site in a module we have no path for is simply omitted.
    if let Some(d) = &m.definition_site {
        if let Some(f) = mod_file.top_level_module_file_path(&d.module) {
            tail.push(Lisp::cons(
                Lisp::atom(quote(f.as_str())),
                Lisp::atom(d.pos.to_string()),
            ));
        }
    }
    // `dropWhileEnd (== A "nil")`.
    while matches!(tail.last(), Some(Lisp::A(s)) if s == "nil") {
        tail.pop();
    }
    out.extend(tail);
    Lisp::L(out)
}

/// `lispifyTokenBased`: the `TokenBased` tag, unquoted.
pub fn lispify_token_based(t: TokenBased) -> Lisp<String> {
    match t {
        TokenBased::TokenBased => Lisp::atom("t"),
        TokenBased::NotOnlyTokenBased => Lisp::atom("nil"),
    }
}

/// `lispifyHighlightingInfo_`: [`show_aspects`] over a whole map.
pub fn lispify_highlighting_info_(
    mod_file: &ModuleToSource,
    info: &HighlightingInfo,
) -> Vec<Lisp<String>> {
    info.to_list()
        .iter()
        .map(|(r, m)| show_aspects(mod_file, r, m))
        .collect()
}

/// What [`lispify_highlighting_info`] decided to do with the information.
///
/// # Deviation from the Haskell original
///
/// Upstream `lispifyHighlightingInfo` runs in `IO` and, in the `Indirect`
/// case, writes a temporary file itself and returns a form naming it.  Doing
/// I/O here would make the encoding untestable and would put a temp-file
/// policy in a pure module, so the port returns the *decision* and lets the
/// caller — [`crate::interaction::emacs_top`] — do the write.  The forms
/// produced are identical.
#[derive(Clone, Debug)]
pub enum LispifiedHighlighting {
    /// Send the information inline.
    Direct(Lisp<String>),
    /// Write `payload` to a temporary file and send
    /// `(agda2-highlight-load-and-delete-action "<path>")`.
    Indirect { payload: String },
}

/// `lispifyHighlightingInfo`.
pub fn lispify_highlighting_info(
    h: &HighlightingInfo,
    remove: RemoveTokenBasedHighlighting,
    method: HighlightingMethod,
    mod_file: &ModuleToSource,
) -> LispifiedHighlighting {
    let mut info = vec![Lisp::atom(match remove {
        RemoveTokenBasedHighlighting::RemoveHighlighting => "remove",
        RemoveTokenBasedHighlighting::KeepHighlighting => "nil",
    })];
    info.extend(lispify_highlighting_info_(mod_file, h));
    match choose_highlighting_method(h, method) {
        HighlightingMethod::Direct => {
            let mut xs = vec![Lisp::atom("agda2-highlight-add-annotations")];
            xs.extend(info.into_iter().map(Lisp::quote));
            LispifiedHighlighting::Direct(Lisp::L(xs))
        }
        HighlightingMethod::Indirect => LispifiedHighlighting::Indirect {
            payload: pretty_show(&Lisp::L(info)),
        },
    }
}

/// The form that names the temporary file written for the `Indirect` case.
pub fn highlight_load_and_delete_action(path: &str) -> Lisp<String> {
    Lisp::L(vec![
        Lisp::atom("agda2-highlight-load-and-delete-action"),
        Lisp::atom(quote(path)),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use agda_syntax::common::aspect::{Aspect, DefinitionSite, NameKind, OtherAspect};
    use agda_syntax::top_level_module_name::boot::{ModuleNameHash, TopLevelModuleName};
    use agda_utils::file_name::AbsolutePath;
    use agda_utils::interner::intern;
    use agda_utils::range::Ranges;

    fn module_named(s: &str) -> TopLevelModuleName<()> {
        TopLevelModuleName {
            range: (),
            id: ModuleNameHash(0),
            parts: agda_utils::list1::List1::singleton(intern(s)),
            inferred: false,
        }
    }

    fn one(rs: &[(i64, i64)], m: Aspects) -> HighlightingInfo {
        HighlightingInfo::singleton(
            &Ranges::from_vec(rs.iter().map(|&(f, t)| Range { from: f, to: t }).collect())
                .unwrap(),
            m,
        )
    }

    #[test]
    fn a_plain_entry_keeps_the_default_token_based_tag() {
        // `mempty @ TokenBased` is `TokenBased`, which prints as `t`, so the
        // trailing-nil drop has nothing to drop here.
        let info = one(&[(1, 4)], Aspects::of_aspect(Aspect::Keyword));
        let m2s = ModuleToSource::new();
        let forms = lispify_highlighting_info_(&m2s, &info);
        assert_eq!(pretty_show(&forms[0]), "(1 4 (keyword) t)");
    }

    #[test]
    fn the_token_based_tag_is_kept_only_when_it_is_t() {
        let mut m = Aspects::of_aspect(Aspect::Keyword);
        m.token_based = TokenBased::NotOnlyTokenBased;
        // `nil` is exactly what a dropped trailing tag would have been, so it
        // is dropped too; this is upstream's behaviour, not an oversight.
        let forms = lispify_highlighting_info_(&ModuleToSource::new(), &one(&[(1, 4)], m));
        assert_eq!(pretty_show(&forms[0]), "(1 4 (keyword))");

        let mut m = Aspects::of_aspect(Aspect::Keyword);
        m.token_based = TokenBased::TokenBased;
        let forms = lispify_highlighting_info_(&ModuleToSource::new(), &one(&[(1, 4)], m));
        assert_eq!(pretty_show(&forms[0]), "(1 4 (keyword) t)");
    }

    #[test]
    fn a_note_is_quoted_and_forces_the_token_based_tag_to_be_kept() {
        let mut m = Aspects::of_aspect(Aspect::Keyword);
        m.note = "a \"note\"".into();
        let forms = lispify_highlighting_info_(&ModuleToSource::new(), &one(&[(1, 4)], m));
        assert_eq!(
            pretty_show(&forms[0]),
            r#"(1 4 (keyword) t "a \"note\"")"#
        );
    }

    #[test]
    fn a_definition_site_becomes_a_cons_of_path_and_position() {
        let m0 = module_named("M");
        let mut m = Aspects::of_aspect(Aspect::Name(Some(NameKind::Function), false));
        m.definition_site = Some(DefinitionSite {
            module: m0.clone(),
            pos: 17,
            here: false,
            anchor: None,
        });
        let mut m2s = ModuleToSource::new();
        m2s.insert(m0, AbsolutePath::from_absolute("/tmp/M.agda"));
        let forms = lispify_highlighting_info_(&m2s, &one(&[(1, 4)], m));
        assert_eq!(
            pretty_show(&forms[0]),
            r#"(1 4 (function) t nil ("/tmp/M.agda" . 17))"#
        );
    }

    #[test]
    fn an_unknown_definition_module_is_omitted_rather_than_fatal() {
        let mut m = Aspects::of_aspect(Aspect::Name(Some(NameKind::Function), false));
        m.definition_site = Some(DefinitionSite {
            module: module_named("Missing"),
            pos: 17,
            here: false,
            anchor: None,
        });
        let forms = lispify_highlighting_info_(&ModuleToSource::new(), &one(&[(1, 4)], m));
        assert_eq!(pretty_show(&forms[0]), "(1 4 (function) t)");
    }

    #[test]
    fn direct_highlighting_quotes_every_element() {
        let info = one(&[(1, 4)], Aspects::of_aspect(Aspect::Keyword));
        let r = lispify_highlighting_info(
            &info,
            RemoveTokenBasedHighlighting::RemoveHighlighting,
            HighlightingMethod::Direct,
            &ModuleToSource::new(),
        );
        let LispifiedHighlighting::Direct(l) = r else {
            panic!("expected Direct")
        };
        assert_eq!(
            pretty_show(&l),
            "(agda2-highlight-add-annotations 'remove '(1 4 (keyword) t))"
        );
    }

    #[test]
    fn indirect_highlighting_hands_back_the_payload_to_write() {
        let info = one(&[(1, 4)], Aspects::of_aspect(Aspect::Keyword));
        let r = lispify_highlighting_info(
            &info,
            RemoveTokenBasedHighlighting::KeepHighlighting,
            HighlightingMethod::Indirect,
            &ModuleToSource::new(),
        );
        let LispifiedHighlighting::Indirect { payload } = r else {
            panic!("expected Indirect")
        };
        assert_eq!(payload, "(nil (1 4 (keyword) t))");
        assert_eq!(
            pretty_show(&highlight_load_and_delete_action("/tmp/x")),
            r#"(agda2-highlight-load-and-delete-action "/tmp/x")"#
        );
    }

    #[test]
    fn a_type_checks_only_map_is_sent_directly_even_when_indirect_was_asked_for() {
        let mut m = Aspects::default();
        m.other_aspects.insert(OtherAspect::TypeChecks);
        let r = lispify_highlighting_info(
            &one(&[(1, 2)], m),
            RemoveTokenBasedHighlighting::KeepHighlighting,
            HighlightingMethod::Indirect,
            &ModuleToSource::new(),
        );
        assert!(matches!(r, LispifiedHighlighting::Direct(_)));
    }
}
