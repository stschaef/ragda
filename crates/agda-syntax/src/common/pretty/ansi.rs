//! Mirrors `Agda.Syntax.Common.Pretty.ANSI`.
//!
//! Renders an [`Aspects`]-annotated document onto a VT100-compatible terminal,
//! turning each [`Aspect`] into the SGR sequence Agda uses for it, and `URL`
//! aspects into OSC 8 hyperlinks.
//!
//! # Deviation from the Haskell original
//!
//! * Upstream renders a `DocTree` (`Agda.Utils.DocTree`), an intermediate tree
//!   of already-laid-out text with the annotations still attached.  That module
//!   is not ported yet, so this works directly on a [`Doc`] through
//!   [`render_decorated`], which is what upstream's own (currently commented
//!   out) `renderAnsiIO` does.  The escape sequences produced are the same.
//! * `putDocTree` consults `optDiagnosticsColour` and `stdoutSupportsANSI` to
//!   decide whether to colour.  Both live in `Agda.Interaction.Options` and
//!   `Agda.Utils.IO.Terminal`, which are not ported; [`put_doc`] therefore
//!   takes the decision as a parameter.
//! * The escape sequences are those `ansi-terminal`'s `setSGRCode` and `osc`
//!   generate.  In particular `setSGR []`, which is what an aspect with no
//!   colour produces, emits `ESC [ m` — a reset with no parameter — and *not*
//!   the empty string.

use super::{render_decorated, render_style, Doc, Style};
use crate::common::aspect::{Aspect, Aspects, Induction, NameKind};
use std::io::Write;

/* -------------------------------------------------------------------------- */
/* The bits of ansi-terminal that are used                                    */
/* -------------------------------------------------------------------------- */

/// `System.Console.ANSI.Types.Color`, in the order that fixes the codes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Color {
    Black,
    Red,
    Green,
    Yellow,
    Blue,
    Magenta,
    Cyan,
    White,
}

impl Color {
    /// `colorToCode`.
    fn code(self) -> u32 {
        self as u32
    }
}

/// `ColorIntensity`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ColorIntensity {
    Dull,
    Vivid,
}

/// `ConsoleLayer`, restricted to the layers Agda sets.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ConsoleLayer {
    Foreground,
    Background,
}

/// `Underlining`, restricted to the styles Agda sets.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Underlining {
    SingleUnderline,
}

/// The `SGR` commands Agda emits.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Sgr {
    Reset,
    SetUnderlining(Underlining),
    SetColor(ConsoleLayer, ColorIntensity, Color),
}

impl Sgr {
    /// `sgrToCode`.
    fn code(self) -> u32 {
        match self {
            Sgr::Reset => 0,
            Sgr::SetUnderlining(Underlining::SingleUnderline) => 4,
            Sgr::SetColor(ConsoleLayer::Foreground, ColorIntensity::Dull, c) => 30 + c.code(),
            Sgr::SetColor(ConsoleLayer::Foreground, ColorIntensity::Vivid, c) => 90 + c.code(),
            Sgr::SetColor(ConsoleLayer::Background, ColorIntensity::Dull, c) => 40 + c.code(),
            Sgr::SetColor(ConsoleLayer::Background, ColorIntensity::Vivid, c) => 100 + c.code(),
        }
    }
}

/// `setSGRCode`: `CSI <params> m`.
///
/// An empty command list yields `ESC [ m`, which terminals read as a reset —
/// this is what `setSGR []` does, and Agda relies on it for aspects that have
/// no colour of their own.
pub fn set_sgr_code(sgrs: &[Sgr]) -> String {
    let params: Vec<String> = sgrs.iter().map(|s| s.code().to_string()).collect();
    format!("\x1b[{}m", params.join(";"))
}

/// `osc pS pT`: OPERATING SYSTEM COMMAND, terminated by ST (`ESC \`).
pub fn osc(p_s: &str, p_t: &str) -> String {
    format!("\x1b]{p_s};{p_t}\x1b\\")
}

/* -------------------------------------------------------------------------- */
/* Aspect to SGR                                                              */
/* -------------------------------------------------------------------------- */

/// `aspSGR`: the terminal rendition Agda gives an aspect.
pub fn asp_sgr(a: &Aspect) -> Vec<Sgr> {
    use ColorIntensity::{Dull, Vivid};
    use ConsoleLayer::Foreground;
    let fg = |i, c| vec![Sgr::SetColor(Foreground, i, c)];
    match a {
        Aspect::URL(_) => vec![Sgr::SetUnderlining(Underlining::SingleUnderline)],
        Aspect::String => fg(Dull, Color::Red),
        Aspect::Number => fg(Dull, Color::Magenta),
        Aspect::PrimitiveType => fg(Dull, Color::Blue),
        Aspect::Name(None, _) => vec![],
        Aspect::Name(Some(nk), _) => match nk {
            NameKind::Bound | NameKind::Generalizable | NameKind::Argument => vec![],
            NameKind::Constructor(Induction::Inductive)
            | NameKind::Constructor(Induction::CoInductive) => fg(Dull, Color::Green),
            NameKind::Field => fg(Vivid, Color::Magenta),
            NameKind::Module => fg(Vivid, Color::Magenta),
            NameKind::Function
            | NameKind::Postulate
            | NameKind::Datatype
            | NameKind::Record
            | NameKind::Primitive => fg(Dull, Color::Blue),
            NameKind::Macro => fg(Dull, Color::Cyan),
        },
        Aspect::Background
        | Aspect::Comment
        | Aspect::Hole
        | Aspect::Keyword
        | Aspect::Markup
        | Aspect::Pragma
        | Aspect::Symbol => vec![],
    }
}

/// `startIO`: what an aspect emits *besides* its rendition when it opens.
/// Only hyperlinks have anything to say.
fn start_io(a: &Aspect) -> String {
    match a {
        Aspect::URL(r) => osc("8", &format!(";{r}")),
        _ => String::new(),
    }
}

/// `endIO`.
fn end_io(a: &Aspect) -> String {
    match a {
        Aspect::URL(_) => osc("8", ";"),
        _ => String::new(),
    }
}

/// `startAnn`.
pub fn start_ann(ann: &Aspects) -> String {
    match &ann.aspect {
        None => String::new(),
        Some(a) => set_sgr_code(&asp_sgr(a)) + &start_io(a),
    }
}

/// `endAnn`.
///
/// Note that the reset is emitted even when the annotation has no aspect at
/// all, matching upstream's `maybe mempty endIO (aspect ann) <> setSGR [Reset]`.
pub fn end_ann(ann: &Aspects) -> String {
    let inner = match &ann.aspect {
        None => String::new(),
        Some(a) => end_io(a),
    };
    inner + &set_sgr_code(&[Sgr::Reset])
}

/* -------------------------------------------------------------------------- */
/* Rendering                                                                  */
/* -------------------------------------------------------------------------- */

/// Render an annotated document for a VT100-compatible terminal.
/// `printTreeAnsi`, as a `String` rather than as an IO action.
pub fn render_ansi(doc: &Doc) -> String {
    render_decorated(doc, start_ann, end_ann)
}

/// Render an annotated document with the annotations dropped.
/// `treeToTextNoAnn` composed with `renderToTree`.
pub fn render_no_ann(doc: &Doc) -> String {
    render_style(Style::default(), doc)
}

/// `putDocTree`: write a document, in colour or not.
pub fn put_doc(out: &mut impl Write, colour: bool, doc: &Doc) -> std::io::Result<()> {
    let s = if colour {
        render_ansi(doc)
    } else {
        render_no_ann(doc)
    };
    out.write_all(s.as_bytes())
}

/// `putDocTreeLn`/`putDocLn`.
pub fn put_doc_ln(out: &mut impl Write, colour: bool, doc: &Doc) -> std::io::Result<()> {
    put_doc(out, colour, doc)?;
    out.write_all(b"\n")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::pretty::{hl_keyword, hl_string, text, url, Doc};

    #[test]
    fn sgr_codes_match_ansi_terminal() {
        assert_eq!(set_sgr_code(&[Sgr::Reset]), "\x1b[0m");
        assert_eq!(set_sgr_code(&[]), "\x1b[m");
        assert_eq!(
            set_sgr_code(&[Sgr::SetColor(
                ConsoleLayer::Foreground,
                ColorIntensity::Dull,
                Color::Red
            )]),
            "\x1b[31m"
        );
        assert_eq!(
            set_sgr_code(&[Sgr::SetColor(
                ConsoleLayer::Foreground,
                ColorIntensity::Vivid,
                Color::Magenta
            )]),
            "\x1b[95m"
        );
        assert_eq!(
            set_sgr_code(&[Sgr::SetUnderlining(Underlining::SingleUnderline)]),
            "\x1b[4m"
        );
    }

    #[test]
    fn a_string_aspect_is_dull_red() {
        let d: Doc = hl_string(text("\"hi\""));
        assert_eq!(render_ansi(&d), "\x1b[31m\"hi\"\x1b[0m");
        // ... and without colour, just the text.
        assert_eq!(render_no_ann(&d), "\"hi\"");
    }

    #[test]
    fn a_keyword_has_no_colour_but_still_resets() {
        // `aspSGR Keyword = []`, and `setSGR [] = ESC[m`; the end marker always
        // emits a reset.
        let d: Doc = hl_keyword(text("where"));
        assert_eq!(render_ansi(&d), "\x1b[mwhere\x1b[0m");
    }

    #[test]
    fn a_url_is_an_underlined_osc8_hyperlink() {
        let d: Doc = url("https://example.com/x");
        assert_eq!(
            render_ansi(&d),
            "\x1b[4m\x1b]8;;https://example.com/x\x1b\\\
             https://example.com/x\
             \x1b]8;;\x1b\\\x1b[0m"
        );
    }

    #[test]
    fn annotations_do_not_affect_the_layout() {
        // The escapes are zero-width as far as the layout is concerned, so the
        // uncoloured rendering of a coloured document is the plain one.
        let plain: Doc = text("abc");
        let fancy: Doc = hl_string(text("abc"));
        assert_eq!(render_no_ann(&plain), render_no_ann(&fancy));
    }
}
