//! Mirrors `Agda.Syntax.Concrete.Glyph`.
//!
//! Agda's pretty-printer and lexer agree on two spellings for a handful of
//! tokens — ASCII (`->`, `\`, `forall`, `..`) and Unicode (`→`, `λ`, `∀`, `…`)
//! — selected by a single global flag (`--no-unicode` / the pragma option
//! `--unicode`). This module owns that table: [`special_characters_for_glyphs`]
//! picks the table for an explicit [`UnicodeOrAscii`], and the free functions
//! ([`arrow`], [`lambda`], [`forall_q`], ...) read the table for whichever
//! mode was last installed with [`unsafe_set_unicode_or_ascii`]. Every glyph
//! choice made here shows up verbatim in a large number of golden test
//! outputs, so the tables are transcribed exactly.
//!
//! # Deviation from the Haskell original
//!
//! * Upstream's global flag is a `Strict.IORef` read and written through
//!   `unsafePerformIO`, which is how Agda smuggles a top-level mutable cell
//!   past Haskell's purity. This crate forbids `unsafe` code entirely, and
//!   doesn't need an escape hatch to get one: a plain [`AtomicBool`] behind a
//!   `static` is a mutable global cell in safe Rust. [`unsafe_set_unicode_or_ascii`]
//!   keeps its name (the *interface* is still unsafe in Haskell's sense — it
//!   is a global side effect that later, unrelated pretty-printing calls will
//!   observe — even though no `unsafe` keyword is involved on either side).
//! * Upstream's glyphs are `Doc` values built with `hlSymbol`, which also
//!   attaches a syntax-highlighting annotation (`Aspect.Symbol`) for emacs/
//!   VS Code. The table below stores the plain text instead — `&'static str`,
//!   which is what upstream's `render` would produce — and the `Doc` layer is
//!   a thin set of accessors on top of it: [`arrow_doc`], [`lambda_doc`],
//!   [`forall_q_doc`], [`braces_prime_doc`], [`dbraces_doc`] and friends, each
//!   of which is the corresponding `&str` accessor wrapped in `hlSymbol`.
//!   Nothing is lost either way, since a `Doc` that is just `hlSymbol s`
//!   renders as `s`; the string accessors stay because the lexer and the
//!   option handling want the text rather than a document. The `_doc` suffix
//!   is the one naming deviation, and it is forced: Rust has no return-type
//!   overloading, so `arrow` cannot be both.

use std::sync::atomic::{AtomicBool, Ordering};

use crate::common::pretty::{braces, empty, hl_symbol, render, text, Doc};
use crate::common::{Boolean, IsBool};

/* -------------------------------------------------------------------------- */
/* Unicode or ASCII                                                           */
/* -------------------------------------------------------------------------- */

/// Whether the pretty-printer is allowed to emit Unicode glyphs.
///
/// `UnicodeOrAscii`. `UnicodeOk` corresponds to `true`, `AsciiOnly` to
/// `false`, per the `Boolean`/`IsBool` instances below.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum UnicodeOrAscii {
    /// Unicode characters are allowed. `UnicodeOk`.
    UnicodeOk,
    /// Stick to ASCII. `AsciiOnly`.
    AsciiOnly,
}

pub use UnicodeOrAscii::{AsciiOnly, UnicodeOk};

/// Every `UnicodeOrAscii`, in declaration order. Mirrors deriving `Bounded`
/// plus `Enum` upstream.
pub const ALL_UNICODE_OR_ASCII: [UnicodeOrAscii; 2] = [UnicodeOk, AsciiOnly];

impl Boolean for UnicodeOrAscii {
    fn from_bool(b: bool) -> Self {
        if b {
            UnicodeOk
        } else {
            AsciiOnly
        }
    }
}

impl IsBool for UnicodeOrAscii {
    fn to_bool(&self) -> bool {
        matches!(self, UnicodeOk)
    }
}

/// The process-global glyph mode, read by [`arrow`], [`lambda`] and friends.
///
/// `unsafeUnicodeOrAsciiIORef`, minus the `unsafePerformIO`: a `static`
/// [`AtomicBool`] is an ordinary mutable global in safe Rust. Defaults to
/// `UnicodeOk`, matching the Haskell initial value.
static UNICODE_MODE: AtomicBool = AtomicBool::new(true);

/// Install the process-global glyph mode. `unsafeSetUnicodeOrAscii`.
///
/// Called once, early, from the option parser (`--unicode`/`--no-unicode`);
/// every later call to [`arrow`], [`lambda`], etc. observes the new mode.
pub fn unsafe_set_unicode_or_ascii(mode: UnicodeOrAscii) {
    UNICODE_MODE.store(mode.to_bool(), Ordering::SeqCst);
}

/// The process-global glyph mode. `unsafeUnicodeOrAscii`.
pub fn unsafe_unicode_or_ascii() -> UnicodeOrAscii {
    UnicodeOrAscii::from_bool(UNICODE_MODE.load(Ordering::SeqCst))
}

/* -------------------------------------------------------------------------- */
/* Glyph tables                                                               */
/* -------------------------------------------------------------------------- */

/// One full set of glyphs, picked by [`special_characters_for_glyphs`].
///
/// `SpecialCharacters`. Field names drop the Haskell record's `_` prefix
/// (used there only to avoid clashing with the top-level functions of the
/// same name, which this module also provides).
#[derive(Clone, Copy)]
pub struct SpecialCharacters {
    /// Double braces around some already-rendered content. `_dbraces`.
    pub dbraces: fn(&str) -> String,
    /// `λ` / `\`. `_lambda`.
    pub lambda: &'static str,
    /// `→` / `->`. `_arrow`.
    pub arrow: &'static str,
    /// `∀` / `forall`. `_forallQ`.
    pub forall_q: &'static str,
    /// `⦇` / `(|`. `_leftIdiomBrkt`.
    pub left_idiom_brkt: &'static str,
    /// `⦈` / `|)`. `_rightIdiomBrkt`.
    pub right_idiom_brkt: &'static str,
    /// `⦇⦈` / `(|)`. `_emptyIdiomBrkt`.
    pub empty_idiom_brkt: &'static str,
    /// `←` / `<-`. `_fromArrow`.
    pub from_arrow: &'static str,
}

const SPECIAL_CHARACTERS_UNICODE: SpecialCharacters = SpecialCharacters {
    dbraces: dbraces_unicode,
    lambda: "\u{03bb}",
    arrow: "\u{2192}",
    forall_q: "\u{2200}",
    left_idiom_brkt: "\u{2987}",
    right_idiom_brkt: "\u{2988}",
    empty_idiom_brkt: "\u{2987}\u{2988}",
    from_arrow: "\u{2190}",
};

const SPECIAL_CHARACTERS_ASCII: SpecialCharacters = SpecialCharacters {
    dbraces: dbraces_ascii,
    lambda: "\\",
    arrow: "->",
    forall_q: "forall",
    left_idiom_brkt: "(|",
    right_idiom_brkt: "|)",
    empty_idiom_brkt: "(|)",
    from_arrow: "<-",
};

fn dbraces_unicode(content: &str) -> String {
    format!("\u{2983} {content} \u{2984}")
}

fn dbraces_ascii(content: &str) -> String {
    format!("{{{}}}", braces_prime(content))
}

/// The glyph table for a given mode. `specialCharactersForGlyphs`.
pub fn special_characters_for_glyphs(mode: UnicodeOrAscii) -> SpecialCharacters {
    match mode {
        UnicodeOk => SPECIAL_CHARACTERS_UNICODE,
        AsciiOnly => SPECIAL_CHARACTERS_ASCII,
    }
}

/// The glyph table for the process-global mode. `specialCharacters`.
fn special_characters() -> SpecialCharacters {
    special_characters_for_glyphs(unsafe_unicode_or_ascii())
}

/* -------------------------------------------------------------------------- */
/* Braces                                                                     */
/* -------------------------------------------------------------------------- */

/// Wrap already-rendered content in `{...}`, padding with a space next to a
/// leading or trailing `-` so the result cannot be misread as the start
/// (`{-`) or end (`-}`) of an Agda block comment. `braces'`.
///
/// Mode-independent: this is the ASCII building block for [`dbraces`], but is
/// also exported standalone upstream (used, for instance, to print record
/// patterns).
pub fn braces_prime(content: &str) -> String {
    match (content.chars().next(), content.chars().last()) {
        (None, _) => "{}".to_string(),
        (Some(first), Some(last)) => {
            let lead = if first == '-' { " " } else { "" };
            let trail = if last == '-' { " " } else { "" };
            format!("{{{lead}{content}{trail}}}")
        }
        (Some(_), None) => unreachable!(),
    }
}

/// Double braces around already-rendered content, in the process-global
/// mode: `⦃ content ⦄` for Unicode, `{{content}}` (with `braces'`'s dash
/// padding on the inner pair) for ASCII. `dbraces`.
pub fn dbraces(content: &str) -> String {
    (special_characters().dbraces)(content)
}

/* -------------------------------------------------------------------------- */
/* Single glyphs, in the process-global mode                                 */
/* -------------------------------------------------------------------------- */

/// The universal quantifier: `∀` or `forall`. `forallQ`.
pub fn forall_q() -> &'static str {
    special_characters().forall_q
}

/// The left idiom bracket: `⦇` or `(|`. `leftIdiomBrkt`.
pub fn left_idiom_brkt() -> &'static str {
    special_characters().left_idiom_brkt
}

/// The right idiom bracket: `⦈` or `|)`. `rightIdiomBrkt`.
pub fn right_idiom_brkt() -> &'static str {
    special_characters().right_idiom_brkt
}

/// The empty idiom brackets: `⦇⦈` or `(|)`. `emptyIdiomBrkt`.
pub fn empty_idiom_brkt() -> &'static str {
    special_characters().empty_idiom_brkt
}

/// The function arrow: `→` or `->`. `arrow`.
pub fn arrow() -> &'static str {
    special_characters().arrow
}

/// The lambda binder: `λ` or `\`. `lambda`.
pub fn lambda() -> &'static str {
    special_characters().lambda
}

/// The "from"/backwards arrow used in `do`-notation pattern binds and
/// generators: `←` or `<-`. `fromArrow`.
pub fn from_arrow() -> &'static str {
    special_characters().from_arrow
}

/* -------------------------------------------------------------------------- */
/* The same glyphs, as documents                                              */
/* -------------------------------------------------------------------------- */

/// Wrap a document in `{...}`, padding with a space next to a leading or
/// trailing `-` so the result cannot be misread as the start (`{-`) or the end
/// (`-}`) of an Agda block comment. `braces'`.
///
/// Like upstream, this has to [`render`](crate::common::pretty::render) its
/// argument in order to see the first and last character; the rendering is
/// then thrown away.
pub fn braces_prime_doc(d: Doc) -> Doc {
    let s = render(&d);
    let space_if_dash = |c: Option<char>| {
        if c == Some('-') {
            text(" ")
        } else {
            empty()
        }
    };
    // `caseList (render d) (braces d) $ \ c cs -> ...`: an empty rendering
    // needs no padding.
    if s.is_empty() {
        braces(d)
    } else {
        braces(
            space_if_dash(s.chars().next())
                .beside(d)
                .beside(space_if_dash(s.chars().last())),
        )
    }
}

/// Double braces around a document, in the process-global mode: `⦃ d ⦄` for
/// Unicode, `{{d}}` (with [`braces_prime_doc`]'s dash padding on the inner
/// pair) for ASCII. `dbraces`.
///
/// Note that the Unicode form pads unconditionally — upstream is
/// `("⦃ " <>) . (<> " ⦄")`, not `<+>` — so `dbraces_doc(empty())` renders as
/// `⦃  ⦄` with two spaces, which is how an absurd instance lambda prints.
pub fn dbraces_doc(d: Doc) -> Doc {
    match unsafe_unicode_or_ascii() {
        UnicodeOk => hl_symbol(text("\u{2983} "))
            .beside(d)
            .beside(hl_symbol(text(" \u{2984}"))),
        AsciiOnly => braces(braces_prime_doc(d)),
    }
}

macro_rules! glyph_doc {
    ($($name:ident => $str_fn:ident, $doc:expr;)*) => {$(
        #[doc = $doc]
        pub fn $name() -> Doc {
            hl_symbol(text($str_fn()))
        }
    )*};
}

glyph_doc! {
    forall_q_doc => forall_q,
        "The universal quantifier, `∀` or `forall`. `forallQ`.";
    left_idiom_brkt_doc => left_idiom_brkt,
        "The left idiom bracket, `⦇` or `(|`. `leftIdiomBrkt`.";
    right_idiom_brkt_doc => right_idiom_brkt,
        "The right idiom bracket, `⦈` or `|)`. `rightIdiomBrkt`.";
    empty_idiom_brkt_doc => empty_idiom_brkt,
        "The empty idiom brackets, `⦇⦈` or `(|)`. `emptyIdiomBrkt`.";
    arrow_doc => arrow,
        "The function arrow, `→` or `->`. `arrow`.";
    lambda_doc => lambda,
        "The lambda binder, `λ` or `\\`. `lambda`.";
    from_arrow_doc => from_arrow,
        "The backwards arrow of a `do` bind, `←` or `<-`. `fromArrow`.";
}

/// A lock serialising the tests that *read* the process-global glyph mode
/// against the one test that *changes* it.
///
/// The mode is a global by design — upstream reaches it through
/// `unsafePerformIO` — so flipping it races with every test anywhere in the
/// crate that renders an arrow, a lambda or a pair of instance braces, and
/// Rust runs test functions in parallel threads.  Every such test takes this
/// lock; the flipping test holds it while the mode is not the default.
///
/// Poisoning is ignored: the guarded data is `()`, so a panicking test leaves
/// nothing inconsistent behind except possibly the mode itself, and the
/// flipping test restores that before it can panic.
#[cfg(test)]
pub(crate) fn unicode_mode_lock() -> std::sync::MutexGuard<'static, ()> {
    static LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
    LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unicode_table_matches_upstream_exactly() {
        let t = special_characters_for_glyphs(UnicodeOk);
        assert_eq!(t.lambda, "λ");
        assert_eq!(t.arrow, "→");
        assert_eq!(t.forall_q, "∀");
        assert_eq!(t.left_idiom_brkt, "⦇");
        assert_eq!(t.right_idiom_brkt, "⦈");
        assert_eq!(t.empty_idiom_brkt, "⦇⦈");
        assert_eq!(t.from_arrow, "←");
        assert_eq!((t.dbraces)("x"), "⦃ x ⦄");
    }

    #[test]
    fn ascii_table_matches_upstream_exactly() {
        let t = special_characters_for_glyphs(AsciiOnly);
        assert_eq!(t.lambda, "\\");
        assert_eq!(t.arrow, "->");
        assert_eq!(t.forall_q, "forall");
        assert_eq!(t.left_idiom_brkt, "(|");
        assert_eq!(t.right_idiom_brkt, "|)");
        assert_eq!(t.empty_idiom_brkt, "(|)");
        assert_eq!(t.from_arrow, "<-");
        assert_eq!((t.dbraces)("x"), "{{x}}");
    }

    #[test]
    fn braces_prime_wraps_the_empty_doc_plainly() {
        assert_eq!(braces_prime(""), "{}");
    }

    #[test]
    fn braces_prime_pads_only_next_to_a_dash() {
        assert_eq!(braces_prime("x"), "{x}");
        // `{-x}` would open a block comment; `x-}` would close one.
        assert_eq!(braces_prime("-x"), "{ -x}");
        assert_eq!(braces_prime("x-"), "{x- }");
        assert_eq!(braces_prime("-"), "{ - }");
    }

    #[test]
    fn dbraces_ascii_composes_braces_prime_inside_plain_braces() {
        assert_eq!(dbraces_ascii("-x"), "{{ -x}}");
    }

    #[test]
    fn global_mode_round_trips_and_is_read_by_every_accessor() {
        // The only test that *writes* process-global state.  It restores the
        // default afterwards so that other tests in this process see
        // `UnicodeOk`, and holds [`unicode_mode_lock`] meanwhile so that no
        // test reading the mode in another thread observes the excursion.
        let _mode = unicode_mode_lock();
        unsafe_set_unicode_or_ascii(AsciiOnly);
        assert_eq!(unsafe_unicode_or_ascii(), AsciiOnly);
        assert_eq!(arrow(), "->");
        assert_eq!(lambda(), "\\");
        assert_eq!(forall_q(), "forall");
        assert_eq!(left_idiom_brkt(), "(|");
        assert_eq!(right_idiom_brkt(), "|)");
        assert_eq!(empty_idiom_brkt(), "(|)");
        assert_eq!(from_arrow(), "<-");
        assert_eq!(dbraces("x"), "{{x}}");

        unsafe_set_unicode_or_ascii(UnicodeOk);
        assert_eq!(unsafe_unicode_or_ascii(), UnicodeOk);
        assert_eq!(arrow(), "→");
        assert_eq!(dbraces("x"), "⦃ x ⦄");
    }

    #[test]
    fn boolean_instance_round_trips() {
        assert!(UnicodeOk.to_bool());
        assert!(!AsciiOnly.to_bool());
        assert_eq!(UnicodeOrAscii::from_bool(true), UnicodeOk);
        assert_eq!(UnicodeOrAscii::from_bool(false), AsciiOnly);
    }
}
