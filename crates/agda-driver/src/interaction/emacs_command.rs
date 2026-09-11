//! Mirrors `Agda.Interaction.EmacsCommand`.
//!
//! The handful of forms that tell Emacs to put text in the information
//! buffer.
//!
//! # Deviation from the Haskell original
//!
//! Upstream's content is a `DocTree` — a pretty-printer document with its
//! [`Aspects`] annotations preserved — and `processAnnotations` splits it into
//! plain text plus a list of highlighting forms, so that the *information
//! buffer* gets syntax colouring too.  `Agda.Utils.DocTree` is on
//! `agda-utils`' explicit deferral list, so the port takes the plain-text
//! path, which is exactly what upstream itself does under `--color=never`
//! (`wantBufferHighlighting` returning `Nothing`).  The commands emitted are
//! the same; only the optional trailing highlighting forms are absent.  When
//! `DocTree` lands, take a `DocTree` and a `Maybe ModuleToSource` here and
//! append `lispify_highlighting_info_`'s output.
//!
//! [`Aspects`]: agda_syntax::common::aspect::Aspects

use crate::interaction::emacs::lisp::{quote, Lisp};

/// `displayInfo header content append`.
///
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
pub fn display_running_info(content: &str) -> Lisp<String> {
    display_info(RUNNING_INFO_HEADER, content, true)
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
            pretty_show(&display_running_info("Checking M")),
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
