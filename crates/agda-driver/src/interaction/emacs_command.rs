//! Mirrors `Agda.Interaction.EmacsCommand`.
//!
//! The handful of forms that tell Emacs to put text in the information
//! buffer.
//!
//! Upstream's content is a `DocTree` — a pretty-printer document with its
//! [`Aspects`] annotations preserved — and `processAnnotations` splits it into
//! plain text plus a list of highlighting forms, so that the *information
//! buffer* gets syntax colouring too, unless `--color=never`
//! (`wantBufferHighlighting` returning `Nothing`).  Here the content is an
//! [`AnnText`], the linearised `DocTree` ([`display_info_ann`]); a producer
//! that has only a plain string hands over an `AnnText` with no regions,
//! which prints as `--color=never` would.
//!
//! [`Aspects`]: agda_syntax::common::aspect::Aspects

use crate::interaction::base::ModuleToSource;
use crate::interaction::emacs::lisp::{quote, Lisp};
use crate::interaction::highlighting::precise::HighlightingInfo;
use agda_syntax::common::pretty::AnnText;

/// `displayInfo header content append m`, for annotated content:
/// `processAnnotations content m`, i.e. the text, then (when `m` is `Just`)
/// `lispifyHighlightingInfo_ m2s` of the `RangeMap` that `linNode` builds,
/// each form quoted.
pub fn display_info_ann(
    header: &str,
    content: &AnnText,
    append: bool,
    m: Option<&ModuleToSource>,
) -> Lisp<String> {
    let mut l = vec![
        Lisp::atom("agda2-info-action"),
        Lisp::atom(quote(header)),
        Lisp::atom(quote(&content.text)),
        Lisp::atom(if append { "t" } else { "nil" }),
    ];
    if let Some(m2s) = m {
        l.extend(
            crate::interaction::highlighting::emacs::lispify_highlighting_info_(m2s, &annotations_map(content))
                .into_iter()
                .map(Lisp::quote),
        );
    }
    Lisp::L(l)
}

/// `linNode`'s `RangeMap`: each region inserted with `RangeMap.insert (<>)`
/// in [`AnnText::ann`]'s order.
pub fn annotations_map(content: &AnnText) -> HighlightingInfo {
    let mut m = HighlightingInfo::new();
    for (from, to, a) in &content.ann {
        let Some(rs) = agda_utils::range::Ranges::from_vec(vec![agda_utils::range::Range {
            from: *from as i64,
            to: *to as i64,
        }]) else {
            continue;
        };
        m = HighlightingInfo::singleton(&rs, a.clone()).merge(&m);
    }
    m
}
/// Displays `content` under `header` in the Agda information buffer.  If
/// `append`, the content is appended to whatever was there; otherwise the
/// previous content is deleted.
pub fn display_info(header: &str, content: &str, append: bool) -> Lisp<String> {
    Lisp::L(vec![
        Lisp::atom("agda2-info-action"),
        Lisp::atom(quote(header)),
        Lisp::atom(quote(content)),
        Lisp::atom(if append { "t" } else { "nil" }),
    ])
}

/// `runningInfoHeader`.
pub const RUNNING_INFO_HEADER: &str = "*Type-checking*";

/// `clearRunningInfo`.
pub fn clear_running_info() -> Lisp<String> {
    display_info(RUNNING_INFO_HEADER, "", false)
}

/// `displayRunningInfo`.
pub fn display_running_info(content: &AnnText, m: Option<&ModuleToSource>) -> Lisp<String> {
    display_info_ann(RUNNING_INFO_HEADER, content, true, m)
}

/// `displayVerboseInfo`.
pub fn display_verbose_info(content: &str) -> Lisp<String> {
    Lisp::L(vec![
        Lisp::atom("agda2-verbose"),
        Lisp::atom(quote(content)),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use agda_syntax::common::pretty::pretty_show;

    /// `processAnnotations`: an outer region inserted after the one nested
    /// in it (`linNode`) wins the nested range's aspect, and splits around
    /// it; under `--color=never` (`None`) nothing follows the text.
    #[test]
    fn annotated_info_buffer_follows_linnode() {
        use agda_syntax::common::aspect::Aspect;
        use agda_syntax::common::pretty::{annotate_aspect, text, AnnText};
        let d = annotate_aspect(
            Aspect::Keyword,
            text("ab").beside(annotate_aspect(Aspect::Symbol, text("c"))).beside(text("d")),
        );
        let t = AnnText::of_doc(&d);
        assert_eq!(t.text, "abcd");
        assert_eq!(
            t.ann.iter().map(|(a, b, _)| (*a, *b)).collect::<Vec<_>>(),
            vec![(2, 3), (0, 4)]
        );
        let m2s = ModuleToSource::new();
        assert_eq!(
            pretty_show(&display_info_ann("*X*", &t, false, Some(&m2s))),
            r#"(agda2-info-action "*X*" "abcd" nil '(0 2 (keyword) t) '(2 3 (keyword) t) '(3 4 (keyword) t))"#
        );
        assert_eq!(
            pretty_show(&display_info_ann("*X*", &t, false, None)),
            r#"(agda2-info-action "*X*" "abcd" nil)"#
        );
    }

    #[test]
    fn display_info_quotes_its_header_and_body() {
        assert_eq!(
            pretty_show(&display_info("*Error*", "boom", false)),
            r#"(agda2-info-action "*Error*" "boom" nil)"#
        );
        assert_eq!(
            pretty_show(&display_info("*Error*", "boom", true)),
            r#"(agda2-info-action "*Error*" "boom" t)"#
        );
    }

    #[test]
    fn clearing_the_running_info_is_an_empty_non_appending_display() {
        // The exact line `test/interaction/*.out` opens most sessions with.
        assert_eq!(
            pretty_show(&clear_running_info()),
            r#"(agda2-info-action "*Type-checking*" "" nil)"#
        );
    }

    #[test]
    fn running_info_appends() {
        assert_eq!(
            pretty_show(&display_running_info(&"Checking M".into(), None)),
            r#"(agda2-info-action "*Type-checking*" "Checking M" t)"#
        );
    }

    #[test]
    fn verbose_info_is_its_own_command() {
        assert_eq!(
            pretty_show(&display_verbose_info("noise")),
            r#"(agda2-verbose "noise")"#
        );
    }
}
