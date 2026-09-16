//! Mirrors `Agda.Syntax.Literal`.
//!
//! A [`Literal`] is the payload of a literal expression or pattern (`3`,
//! `3.14`, `"hi"`, `'x'`, a quoted name, or an interaction-point reference
//! produced by `quoteGoal`/reflection). [`RLiteral`] is the range-decorated
//! variant used in the concrete syntax (`Literal' Range` upstream, i.e.
//! `Ranged Literal`).
//!
//! # Representation notes
//!
//! * **`LitNat`** carries an arbitrary-precision [`num_bigint::BigInt`],
//!   exactly like Haskell's `Integer`. Agda programs genuinely compute with
//!   bignums (unary/binary literal encodings, `Data.Nat` arithmetic reflected
//!   into terms, GMP-scale user inputs); truncating to a fixed-width integer
//!   would silently corrupt those programs, so we do not.
//! * **`LitWord64`** is `u64`, matching `Data.Word.Word64` exactly.
//! * **`LitFloat`** is `f64` (`Double` upstream), but note carefully: `Eq`
//!   and `Ord` for [`Literal`] do *not* use `f64`'s native `PartialEq`/
//!   `PartialOrd` (which conflate `0.0`/`-0.0` and have no total order over
//!   `NaN`). They use [`double_denot_eq`]/[`double_denot_ord`], which mirror
//!   Agda's `Agda.Utils.Float.doubleDenotEq`/`doubleDenotOrd`: bitwise
//!   (IEEE-754 bit-pattern) comparison, so `0.0 /= -0.0`, every `NaN` bit
//!   pattern is identified with every other, and the resulting order is
//!   total. See the doc comments on those functions for the exact (and
//!   deliberately unintuitive) ordering upstream specifies.
//! * **`LitString`** is `Rc<str>`, not `agda_utils::Symbol`. A `Symbol` is
//!   for identifiers: a small, closed, *reused* set of names that benefits
//!   from being interned once into a global table addressed by index, and
//!   whose backing memory is deliberately leaked for the run of the
//!   compiler. Program string constants (`LitString`) are user *data*:
//!   arbitrarily large, not looked up by name, and with no reuse benefit
//!   from a shared table — interning them would just leak unbounded memory
//!   for no gain. What upstream's `Text` actually buys here is O(1),
//!   allocation-free cloning of an immutable buffer (a `Text` value is a
//!   thin wrapper around a shared, immutable byte array), which is exactly
//!   what `Rc<str>` gives in Rust, without global, unbounded interning.
//! * **`LitChar`** is `u32`, *not* `char`. Haskell's `Char` is (up to `chr`'s
//!   bounds check) any code point `0 ..= 0x10FFFF`, *including* the UTF-16
//!   surrogate range `0xD800 ..= 0xDFFF`, which is not a valid Unicode scalar
//!   value and therefore cannot be represented by Rust's `char` at all. Agda's
//!   lexer does not validate this: `test/Fail/Issue4999.agda` contains the
//!   escape `'\xD800'` and lexes fine upstream (the file fails later, for an
//!   unrelated reason). Storing a `char` here would make this port *reject a
//!   file that Agda accepts* — a behavioural difference, not a representation
//!   detail — so [`Literal::LitChar`] holds the raw scalar value and
//!   [`crate::parser::string_literals`] accepts surrogates. See that variant's
//!   own documentation, and `render_lit_char` for how an unpaired surrogate
//!   is printed.
//! * **`LitQName`** and **`LitMeta`** hold `QName` (from
//!   `crate::abstract_syntax::name`) and `MetaId` (from `crate::common`)
//!   respectively, following [`../../PORTING.md`] naming. `LitMeta`'s pair of
//!   fields is boxed into a [`LitMetaPayload`]; see that variant's
//!   documentation for why.
//!
//! # Size
//!
//! `size_of::<Literal>()` is pinned by `tests::literal_size_is_pinned`, so
//! that a change which re-inflates the enum — and with it every `RLiteral`,
//! every `Token`, and every element of the lexer's token vector — fails
//! loudly rather than silently costing hundreds of megabytes on a large
//! development. The number is **320 bytes** on a 64-bit target, and it is
//! [`Literal::LitQName`] that sets it: `abstract_syntax::name::QName` is
//! itself 320 bytes, because a `Name` embeds two whole
//! `concrete::name::Name`s by value. Every other variant fits in 40 —
//! including [`Literal::LitMeta`], whose 88-byte payload is boxed for exactly
//! this reason. See that test for the details.
//!
//! Haskell's `Pretty Literal` instance *is* ported (see below); it is what
//! the concrete-syntax pretty-printer uses, so it is the one whose output is
//! compared against golden files. [`std::fmt::Display`] is kept alongside it
//! for diagnostics that have no `Doc` to hand. Both reproduce the escaping
//! rules (`showText`/`showChar'`/`showLitChar`) for `LitString` and
//! `LitChar`.
//!
//! This paragraph used to end "upstream inserts an extra `\&` escape between
//! two adjacent renderings that would otherwise be mis-parsed when read back
//! … These renderings are never re-parsed, so that disambiguation is
//! omitted." **Both halves of that were false.** `protectEsc` *is* ported —
//! [`protect_esc`], called from [`render_lit_char`] — and these renderings are
//! not only diagnostics: [`show_text`] and [`show_lit_char_quoted`] are
//! `primShowString` and `primShowChar`, whose results are `String` values a
//! program computes with and the conversion checker believes. The sentence was
//! describing a simplification that had already been undone.
//!
//! Haskell's `NFData Literal` instance (`rnf`) has no counterpart: Rust has
//! no lazy evaluation to force, so every field here is already in normal
//! form once constructed.
//!
//! # Invariants
//!
//! None beyond those of the payload types themselves; `Literal` is a plain
//! sum of already-valid values.

use crate::abstract_syntax::name::QName;
use crate::common::pretty::{hl_number, hl_string, text, Doc, Pretty};
use crate::common::{MetaId, Ranged};
use crate::position::{KillRange, Range};
use crate::top_level_module_name::TopLevelModuleName;
use num_bigint::BigInt;
use std::cmp::Ordering;
use std::rc::Rc;

/// A [`Literal`] decorated with the range of its occurrence in the source.
///
/// `RLiteral` upstream, defined as `type RLiteral = Ranged Literal`.
pub type RLiteral = Ranged<Literal>;

/// The payload of [`Literal::LitMeta`], boxed out of the enum so that the
/// rarest literal does not set the size of every token in the stream.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LitMetaPayload {
    pub module_name: TopLevelModuleName<Range>,
    pub meta: MetaId,
}


/// The value of a literal expression or pattern.
///
/// `Literal` upstream. See the module documentation for the representation
/// of each field.
#[derive(Clone, Debug)]
pub enum Literal {
    /// An arbitrary-precision natural-or-negative integer literal, e.g. `42`
    /// or a literal produced by reflecting `Data.Nat`/`Data.Integer` values.
    LitNat(BigInt),
    /// A fixed-width `Word64` literal.
    LitWord64(u64),
    /// A floating-point literal.
    LitFloat(f64),
    /// A string literal.
    LitString(Rc<str>),
    /// A character literal, stored as a raw Unicode scalar *value* rather than
    /// a `char`.
    ///
    /// # Deviation from the Haskell original
    ///
    /// This must not be a Rust `char`. Haskell's `Char` spans the whole 21-bit
    /// range including the UTF-16 surrogates `U+D800..U+DFFF`, Rust's `char`
    /// excludes them, and Agda's lexer does **not** validate: the escape
    /// `'\xD800'` appears in `test/Fail/Issue4999.agda` and lexes fine
    /// upstream, failing later for an unrelated reason. Storing a `char` here
    /// would make us reject a file that Agda accepts, which is a behavioural
    /// difference rather than a representation detail.
    LitChar(u32),
    /// A quoted qualified name, e.g. produced by `quote`.
    LitQName(Box<QName>),
    /// A reference to an interaction point / metavariable inside a specific
    /// top-level module, e.g. produced by unquoting or the interactive
    /// toplevel. The first field never carries its own range beyond `Range`
    /// itself (it is `killRange`d before being embedded, exactly as
    /// `RangeFile::name` is — see `crate::position`).
    ///
    /// # Deviation from the Haskell original
    ///
    /// The payload is boxed. `TopLevelModuleName<Range>` is by far the largest
    /// thing any literal holds, and unboxed it sets the size of `Literal`, and
    /// hence of `RLiteral` and of `Token` — 120 bytes for every token in the
    /// stream, when every other variant fits in 64. Boxing the rarest variant
    /// (a reflected metavariable, essentially absent from ordinary source)
    /// roughly halves the memory of a token stream: measured over agda-stdlib
    /// plus the Cubical library, 328 MB of `Vec<Token>` becomes about 175 MB.
    LitMeta(Box<LitMetaPayload>),
}

impl Literal {
    /// The position of this literal's constructor in the declaration order
    /// of [`Literal`], used to totally order literals of different variants.
    ///
    /// Mirrors the chain of `LT`/`GT` fallback clauses in the upstream `Ord`
    /// instance. See that instance's doc comment on [`Ord for Literal`] for
    /// why upstream's chain is *not* total, and how this port completes it.
    fn variant_rank(&self) -> u8 {
        match self {
            Literal::LitNat(_) => 0,
            Literal::LitWord64(_) => 1,
            Literal::LitFloat(_) => 2,
            Literal::LitString(_) => 3,
            Literal::LitChar(_) => 4,
            Literal::LitQName(_) => 5,
            Literal::LitMeta(..) => 6,
        }
    }
}

/// Denotational equality for `f64`, mirroring `Agda.Utils.Float.doubleDenotEq`.
///
/// Compares the raw IEEE-754 bit patterns (`castDoubleToWord64` upstream,
/// `f64::to_bits` here) rather than using `==`, except that *every* `NaN` bit
/// pattern is treated as equal to every other (upstream funnels all of them
/// through `Nothing`, since `doubleToWord64` rejects `NaN` outright). The
/// practical upshot, matching upstream's comment on `Eq Literal`: `0.0` and
/// `-0.0` compare *unequal* here (unlike `f64`'s own `PartialEq`), because
/// Haskell's `Eq Double` conflating them was exploitable to prove a
/// contradiction (agda/agda#2169).
pub fn double_denot_eq(x: f64, y: f64) -> bool {
    double_denot_key(x) == double_denot_key(y)
}

/// Denotational (total) ordering for `f64`, mirroring
/// `Agda.Utils.Float.doubleDenotOrd`.
///
/// Like [`double_denot_eq`], this compares raw bit patterns with all `NaN`s
/// identified, giving a genuine total order (unlike `f64::partial_cmp`,
/// which returns `None` for `NaN`). The order is deliberately *not* the
/// numeric order: because the IEEE-754 sign bit is the most significant bit
/// of the pattern, every negative number's bit pattern is numerically larger
/// (as an unsigned integer) than every positive number's, and it grows
/// *with* the magnitude of the negative number. So the induced order is:
///
/// `NaN < +0.0 < ... < +1.0 < ... < +Infinity < -0.0 < -1.0 < ... < -Infinity`
///
/// i.e. `NaN` sorts lowest, then positive numbers increasing, then *all*
/// negative numbers (each larger than any positive number), increasing in
/// magnitude, with `-Infinity` largest. This is exactly upstream's `Ord
/// Double` via `doubleToWord64`, whose own comment calls it "deeply
/// unintuitive" but requires a total order consistent with
/// [`double_denot_eq`].
pub fn double_denot_ord(x: f64, y: f64) -> Ordering {
    double_denot_key(x).cmp(&double_denot_key(y))
}

/// `doubleToWord64`: `None` for any `NaN` (all identified with each other),
/// `Some` of the raw bit pattern otherwise.
fn double_denot_key(x: f64) -> Option<u64> {
    if x.is_nan() { None } else { Some(x.to_bits()) }
}

impl PartialEq for Literal {
    fn eq(&self, other: &Self) -> bool {
        use Literal::*;
        match (self, other) {
            (LitNat(n), LitNat(m)) => n == m,
            (LitWord64(n), LitWord64(m)) => n == m,
            (LitFloat(x), LitFloat(y)) => double_denot_eq(*x, *y),
            (LitString(s), LitString(t)) => s == t,
            (LitChar(c), LitChar(d)) => c == d,
            (LitQName(x), LitQName(y)) => x == y,
            (LitMeta(a), LitMeta(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for Literal {}

/// Total ordering over [`Literal`].
///
/// # Deviation from the Haskell original
///
/// Upstream's `Ord Literal` instance orders different constructors by a
/// chain of `compare LitNat{} _ = LT; compare _ LitNat{} = GT; ...` clauses,
/// but the chain stops one link short: the final two clauses, which would
/// place `LitMeta` last, are commented out. Comparing a `LitMeta` against
/// any *other* constructor is therefore a partial function in Haskell — it
/// throws an incomplete-pattern-match error at runtime. This looks like an
/// oversight (the commented-out clauses are exactly what the pattern
/// naturally continues with) rather than an intentional design choice, and
/// no valid program could depend on the crash. This port completes the
/// order instead of replicating the partiality: constructors are ranked by
/// their declaration order (see [`Literal::variant_rank`]), which places
/// `LitMeta` last, i.e. exactly where the commented-out clauses would have
/// put it.
impl PartialOrd for Literal {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Literal {
    fn cmp(&self, other: &Self) -> Ordering {
        use Literal::*;
        match (self, other) {
            (LitNat(n), LitNat(m)) => n.cmp(m),
            (LitWord64(n), LitWord64(m)) => n.cmp(m),
            (LitFloat(x), LitFloat(y)) => double_denot_ord(*x, *y),
            (LitString(s), LitString(t)) => s.cmp(t),
            (LitChar(c), LitChar(d)) => c.cmp(d),
            (LitQName(x), LitQName(y)) => x.cmp(y),
            (LitMeta(a), LitMeta(b)) => a.cmp(b),
            _ => self.variant_rank().cmp(&other.variant_rank()),
        }
    }
}

impl KillRange for Literal {
    fn kill_range(self) -> Literal {
        use Literal::*;
        match self {
            // Ranges are not forced/stored in these variants to begin with.
            LitNat(x) => LitNat(x),
            LitWord64(x) => LitWord64(x),
            LitFloat(x) => LitFloat(x),
            LitString(x) => LitString(x),
            LitChar(x) => LitChar(x),
            LitQName(x) => LitQName(Box::new((*x).kill_range())),
            LitMeta(payload) => {
                // Destructure the box rather than rebuilding it, so that
                // `kill_range` on a `LitMeta` reuses the existing allocation.
                let LitMetaPayload { module_name, meta } = *payload;
                LitMeta(Box::new(LitMetaPayload {
                    module_name: module_name.kill_range(),
                    meta,
                }))
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Display (in place of the upstream `Pretty Literal` instance)               */
/* -------------------------------------------------------------------------- */

impl std::fmt::Display for Literal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Literal::LitNat(n) => write!(f, "{n}"),
            Literal::LitWord64(n) => write!(f, "{n}"),
            Literal::LitFloat(d) => write!(f, "{d}"),
            Literal::LitString(s) => write!(f, "{}", show_text(s)),
            Literal::LitChar(c) => write!(f, "{}", show_lit_char_quoted(*c)),
            Literal::LitQName(x) => write!(f, "{x:?}"),
            Literal::LitMeta(m) => write!(f, "{:?}", m.meta),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Pretty                                                                     */
/* -------------------------------------------------------------------------- */

/// `instance Pretty Literal`.
///
/// This is the instance `Agda.Syntax.Concrete.Pretty` needs for
/// [`Expr::Lit`](crate::concrete::Expr::Lit) and
/// [`Pattern::LitP`](crate::concrete::Pattern::LitP), so its output is
/// compared byte for byte against the golden `.err` files.
///
/// # Deviation from the Haskell original
///
/// Two variants cannot be produced by the pretty-printer faithfully here and
/// fall back on [`std::fmt::Display`]:
///
/// * `LitQName` needs `Pretty` for
///   [`abstract_syntax::name::QName`](crate::abstract_syntax::name::QName),
///   whose instance lives in `Agda.Syntax.Abstract.Name`, not yet ported.
/// * `LitMeta` prints the module name too, which `Display` does not know how
///   to spell either.
///
/// Neither variant can occur in concrete syntax: both are built by the type
/// checker (reflection and interaction metas respectively), never by the
/// parser, so no concrete-syntax document can contain one.
impl Pretty for Literal {
    fn pretty(&self) -> Doc {
        match self {
            Literal::LitNat(n) => hl_number(text(n.to_string())),
            Literal::LitWord64(n) => hl_number(text(n.to_string())),
            // Not `format!("{d}")`: `Pretty f64` is Haskell's `show` minus a
            // trailing `.0`, which differs from Rust's `Display` on large and
            // small magnitudes (`1.0e20` vs `100000000000000000000`).
            Literal::LitFloat(d) => hl_number(d.pretty()),
            Literal::LitString(s) => hl_string(text(show_text(s))),
            Literal::LitChar(c) => {
                hl_string(text(show_lit_char_quoted(*c)))
            }
            Literal::LitQName(_) | Literal::LitMeta(_) => text(self.to_string()),
        }
    }
}

/// `showChar'`, whole:
///
/// ```haskell
/// showChar' '"' = showString "\\\""
/// showChar' c | escapeMe c = showLitChar c
///             | otherwise  = showString [c]
///   where escapeMe c = not (isPrint c) || c == '\\'
/// ```
///
/// [`render_lit_char`] is only the second and third clauses; the `'"'` clause
/// is separate because it fires *regardless of printability*, and `"` is
/// printable.  [`render_string_body`] has always had this case inline, which
/// is why `showText` was right and `pretty (LitChar '"')` was not: it rendered
/// `'"'` where upstream renders `'\"'`.
///
/// That is one character's worth of error text in the pretty-printer — but it
/// is `primShowChar`'s whole answer, and `primShowChar` is a value the
/// conversion checker believes, so the two callers now share one function.
#[must_use]
pub fn show_char_prime(c: u32, next_first: Option<char>) -> String {
    if c == u32::from('"') {
        "\\\"".to_string()
    } else {
        render_lit_char(c, next_first)
    }
}

/// `prettyShow (LitChar c)`: `"'" ++ showChar' c "'"`.
///
/// This is `primShowChar`'s implementation — `mkPrimFun1 (T.pack . prettyShow
/// . LitChar)` — and so it lives here beside the escaping rather than in
/// `agda-tc`, where it would be a second transcription of the same table.
#[must_use]
pub fn show_lit_char_quoted(c: u32) -> String {
    format!("'{}'", show_char_prime(c, Some('\'')))
}

/// `showText`: a double-quoted, escaped rendering of a string literal's
/// contents.
///
/// Public because it is also `primShowString`: `mkPrimFun1 (T.pack .
/// prettyShow . LitString)`.
#[must_use]
pub fn show_text(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    out.push_str(&render_string_body(s));
    out.push('"');
    out
}

/// Escapes every character of `s` as `showChar'`/`showLitChar` would,
/// resolved right-to-left so that each character's escaping decision can see
/// the first character of what follows it (needed to special-case `"`, which
/// `showChar'` always escapes regardless of printability).
fn render_string_body(s: &str) -> String {
    let mut pieces: Vec<String> = Vec::new();
    let mut next_first: Option<char> = None;
    for c in s.chars().rev() {
        // A `&str` cannot contain a surrogate, so `c as u32` is always a
        // scalar value `render_lit_char` can turn back into a `char`.
        //
        // The `"` case used to be spelled out here rather than called: it is
        // `show_char_prime`'s first clause, and having that clause in one
        // place and not the other is exactly how `pretty (LitChar '"')` came
        // to disagree with this function.
        let piece = show_char_prime(c as u32, next_first);
        next_first = piece.chars().next();
        pieces.push(piece);
    }
    pieces.reverse();
    pieces.concat()
}

/// `showLitChar`, restricted to the `escapeMe` cases (`showChar'` already
/// passes ordinary printable characters through unescaped and handles `"`
/// itself). `next_first` is the first character of whatever will be printed
/// immediately after this one, used the same way upstream's `protectEsc`
/// examines its `ShowS` continuation.
///
/// Takes a raw scalar value rather than a `char` because [`Literal::LitChar`]
/// does; see that variant's documentation.
///
/// # Unpaired surrogates
///
/// A `c` in `0xD800 ..= 0xDFFF` is not a `char`, so the `char`-shaped analysis
/// below cannot run on it. This is not a case where a choice has to be
/// invented: upstream's `showLitChar` handles it by its *first* clause,
///
/// ```haskell
/// showLitChar c s | c > '\DEL' = showChar '\\' (protectEsc isDigit (shows (ord c)) s)
/// ```
///
/// which fires for every code point above `U+007F` — surrogates included —
/// and prints a backslash followed by the *decimal* code point, with
/// `protectEsc` guarding a following digit. `'\xD800'` therefore prints as
/// `'\55296'` upstream, and does here. (It reaches that clause because
/// `Data.Char.isPrint` is `False` for general category `Cs`, so `showChar'`
/// classifies a surrogate as `escapeMe`.) The branch below is exactly the
/// non-ASCII branch of the `char` path, lifted out so it can run without a
/// `char`.
fn render_lit_char(c: u32, next_first: Option<char>) -> String {
    let Some(c) = char::from_u32(c) else {
        // In practice always an unpaired surrogate: `read_num_acc` in
        // `crate::parser::string_literals` rejects anything above `0x10FFFF`,
        // and every other value in range is a valid `char`. A value from some
        // other source that is out of range entirely still renders correctly
        // here — `showLitChar`'s `c > '\DEL'` clause is just `ord c` in
        // decimal, which is what this is.
        return protect_esc(&format!("\\{c}"), next_first, |n| n.is_ascii_digit());
    };
    if !is_print(c) || c == '\\' {
        match c {
            '\\' => "\\\\".to_string(),
            '\u{7}' => "\\a".to_string(),
            '\u{8}' => "\\b".to_string(),
            '\u{c}' => "\\f".to_string(),
            '\n' => "\\n".to_string(),
            '\r' => "\\r".to_string(),
            '\t' => "\\t".to_string(),
            '\u{b}' => "\\v".to_string(),
            '\u{7f}' => "\\DEL".to_string(),
            '\u{e}' => protect_esc("\\SO", next_first, |n| n == 'H'),
            c if (c as u32) < 0x80 => {
                let idx = c as u32 as usize;
                format!("\\{}", ASCII_CONTROL_NAMES[idx])
            }
            c => protect_esc(&format!("\\{}", c as u32), next_first, |n| n.is_ascii_digit()),
        }
    } else {
        c.to_string()
    }
}

/// `protectEsc`: append the ambiguity-breaking empty escape `\&` if the
/// following character (as it will actually be printed) would otherwise be
/// read as a continuation of this escape.
fn protect_esc(rendered: &str, next_first: Option<char>, ambiguous: impl Fn(char) -> bool) -> String {
    match next_first {
        Some(c) if ambiguous(c) => format!("{rendered}\\&"),
        _ => rendered.to_string(),
    }
}

/// Approximation of Haskell's `Data.Char.isPrint`. Rust has no direct
/// equivalent of GHC's full Unicode general-category classification; this
/// uses `char::is_control` (Unicode category `Cc`), which agrees with
/// `isPrint`'s negation on every ASCII control character and `DEL` — the
/// only inputs [`render_lit_char`] is ever asked to classify from
/// [`crate::parser::string_literals`] output. It disagrees with upstream on
/// some non-ASCII "not really printable" categories (private-use,
/// unassigned, .. ), which only affects cosmetic escaping of exotic
/// characters in diagnostic output, never program semantics.
fn is_print(c: char) -> bool {
    crate::unicode::is_print(c)
}

/// The ASCII control-code names, indexed by code point `0..=31`. Shared with
/// [`crate::parser::string_literals`]'s escape table (`sillyEscapeChars`
/// upstream), which decodes `\NUL`..`\US` back into these same characters.
pub(crate) const ASCII_CONTROL_NAMES: [&str; 32] = [
    "NUL", "SOH", "STX", "ETX", "EOT", "ENQ", "ACK", "BEL", "BS", "HT", "LF", "VT", "FF", "CR",
    "SO", "SI", "DLE", "DC1", "DC2", "DC3", "DC4", "NAK", "SYN", "ETB", "CAN", "EM", "SUB", "ESC",
    "FS", "GS", "RS", "US",
];

#[cfg(test)]
mod tests {
    use super::*;

    fn nat(n: i64) -> Literal {
        Literal::LitNat(BigInt::from(n))
    }

    fn string(s: &str) -> Literal {
        Literal::LitString(Rc::from(s))
    }

    fn ch(c: char) -> Literal {
        Literal::LitChar(c as u32)
    }

    /* ---------------------------------------------------------------- */
    /* Size                                                              */
    /* ---------------------------------------------------------------- */

    /// `Literal` is embedded in `RLiteral`, which is embedded in the lexer's
    /// `Token`, of which a whole-library parse holds millions. Its size is
    /// therefore a headline number for this port (see `PORTING.md`, "Memory
    /// is a first-class goal") and is pinned here on purpose: if this test
    /// fails, someone has changed the size of a payload type, and the token
    /// stream just grew or shrank by that much times the number of tokens.
    ///
    /// The number below is what the enum measures on a 64-bit target. Two
    /// things about it are worth recording, because they are the reason the
    /// variants are shaped the way they are:
    ///
    /// * [`Literal::LitMeta`]'s payload is boxed. Unboxed, a
    ///   `TopLevelModuleName<Range>` (72 bytes) plus a `MetaId` (16) is an
    ///   88-byte variant for a *reflected metavariable*, something essentially
    ///   absent from ordinary source. Boxed it costs 8. When this boxing was
    ///   measured against the then-current tree it took `Token` from 120 bytes
    ///   to 64, i.e. 328 MB of `Vec<Token>` over agda-stdlib plus the Cubical
    ///   library down to about 175 MB.
    /// * [`Literal::LitQName`] is boxed for the same reason, and it is the
    ///   change that actually brought this number down.
    ///   `abstract_syntax::name::QName` is 320 bytes — a `ModuleName` (a `Vec`)
    ///   plus a `Name`, and a `Name` embeds two whole `concrete::name::Name`s
    ///   by value — so unboxed it set `Literal`s size single-handedly. Boxing
    ///   it took `Literal` from 320 bytes to 32 and `Token` from 352 to 64.
    ///   Shrinking `abstract_syntax::name::QName` itself (RECONCILE item 20b)
    ///   is still worth doing, but it no longer gates this number.
    #[test]
    #[cfg(target_pointer_width = "64")]
    fn literal_size_is_pinned() {
        assert_eq!(
            std::mem::size_of::<Literal>(),
            LITERAL_SIZE_BYTES,
            "size_of::<Literal>() changed; see this test's documentation \
             before updating the constant, and re-measure the token stream"
        );
        // The boxed variant must not be what sets the size.
        assert!(std::mem::size_of::<Box<LitMetaPayload>>() <= 16);
    }

    /// Pinned in a constant so the assertion message names it. The value is
    /// for a 64-bit target, which is the only kind this port targets.
    #[cfg(target_pointer_width = "64")]
    const LITERAL_SIZE_BYTES: usize = 32;

    /* ---------------------------------------------------------------- */
    /* Float denotational equality / ordering                            */
    /* ---------------------------------------------------------------- */

    #[test]
    fn nan_equals_nan_denotationally() {
        // Unlike f64's native PartialEq (NaN != NaN), the denotational
        // equality upstream funnels every NaN through `Nothing`.
        let a = Literal::LitFloat(f64::NAN);
        let b = Literal::LitFloat(-f64::NAN);
        assert_eq!(a, b);
        assert_eq!(double_denot_ord(f64::NAN, -f64::NAN), Ordering::Equal);
    }

    #[test]
    fn positive_and_negative_zero_are_denotationally_distinct() {
        // The whole point of the `doubleDenotEq` comparison (agda/agda#2169):
        // 0.0 == -0.0 under f64's PartialEq, but must NOT be equal here.
        assert_ne!(0.0_f64.to_bits(), (-0.0_f64).to_bits());
        assert!(!double_denot_eq(0.0, -0.0));
        assert_ne!(Literal::LitFloat(0.0), Literal::LitFloat(-0.0));
    }

    #[test]
    fn nan_sorts_below_everything_else() {
        assert_eq!(double_denot_ord(f64::NAN, f64::NEG_INFINITY), Ordering::Less);
        assert_eq!(double_denot_ord(f64::NAN, 0.0), Ordering::Less);
        assert_eq!(double_denot_ord(f64::NAN, -0.0), Ordering::Less);
    }

    #[test]
    fn negative_numbers_sort_above_all_positive_numbers() {
        // The "deeply unintuitive" part of doubleDenotOrd: every negative
        // number's bit pattern outranks every positive one.
        assert_eq!(double_denot_ord(-1.0, f64::INFINITY), Ordering::Greater);
        assert_eq!(double_denot_ord(-0.0, f64::INFINITY), Ordering::Greater);
        assert_eq!(double_denot_ord(f64::NEG_INFINITY, 1.0), Ordering::Greater);
    }

    #[test]
    fn among_positives_the_order_matches_numeric_order() {
        assert_eq!(double_denot_ord(0.0, 1.0), Ordering::Less);
        assert_eq!(double_denot_ord(1.0, f64::INFINITY), Ordering::Less);
    }

    #[test]
    fn among_negatives_the_order_matches_magnitude() {
        // More negative (larger magnitude) sorts greater, since the
        // exponent/mantissa bits grow with magnitude regardless of sign bit.
        assert_eq!(double_denot_ord(-1.0, -2.0), Ordering::Less);
        assert_eq!(double_denot_ord(-2.0, f64::NEG_INFINITY), Ordering::Less);
        assert_eq!(double_denot_ord(-0.0, -1.0), Ordering::Less);
    }

    /* ---------------------------------------------------------------- */
    /* LitNat: no silent truncation                                      */
    /* ---------------------------------------------------------------- */

    #[test]
    fn lit_nat_holds_values_wider_than_i64() {
        let huge: BigInt = "123456789012345678901234567890123456789".parse().unwrap();
        let lit = Literal::LitNat(huge.clone());
        assert_eq!(lit, Literal::LitNat(huge.clone()));
        // Distinguishable from any i64-range approximation.
        assert_ne!(lit, Literal::LitNat(BigInt::from(i64::MAX)));
    }

    #[test]
    fn lit_nat_orders_by_bignum_value() {
        assert!(nat(2) < nat(10)); // would be misordered ("10" < "2") by a naive string compare
        assert!(nat(-5) < nat(0));
    }

    /* ---------------------------------------------------------------- */
    /* LitString / LitChar / LitWord64 equality and ordering             */
    /* ---------------------------------------------------------------- */

    #[test]
    fn strings_compare_by_content() {
        assert_eq!(string("hi"), string("hi"));
        assert_ne!(string("hi"), string("bye"));
        assert!(string("a") < string("b"));
    }

    #[test]
    fn lit_string_clone_shares_the_buffer() {
        let lit = string("shared");
        let cloned = lit.clone();
        if let (Literal::LitString(a), Literal::LitString(b)) = (&lit, &cloned) {
            assert!(Rc::ptr_eq(a, b));
        } else {
            panic!("expected LitString");
        }
    }

    #[test]
    fn chars_and_word64s_compare_structurally() {
        assert_eq!(ch('a'), ch('a'));
        assert!(ch('a') < ch('b'));
        assert_eq!(Literal::LitWord64(7), Literal::LitWord64(7));
        assert!(Literal::LitWord64(1) < Literal::LitWord64(2));
    }

    #[test]
    fn lit_char_can_hold_an_unpaired_surrogate() {
        // Haskell's `Char` holds these and Agda's lexer never validates them:
        // `test/Fail/Issue4999.agda` contains `'\xD800'`. A `char`-based
        // representation could not even construct this value.
        let lo = Literal::LitChar(0xD800);
        let hi = Literal::LitChar(0xDFFF);
        assert_eq!(lo, Literal::LitChar(0xD800));
        assert_ne!(lo, hi);
        assert!(lo < hi);
        // And it still sorts between the code points on either side of the
        // surrogate block, i.e. `Ord` is the plain scalar-value order.
        assert!(ch('\u{D7FF}') < lo);
        assert!(hi < ch('\u{E000}'));
    }

    /* ---------------------------------------------------------------- */
    /* Cross-variant ordering                                            */
    /* ---------------------------------------------------------------- */

    #[test]
    fn different_variants_never_compare_equal() {
        assert_ne!(nat(0), Literal::LitWord64(0));
        assert_ne!(Literal::LitWord64(0), Literal::LitFloat(0.0));
    }

    #[test]
    fn variants_are_totally_ordered_by_declaration_order() {
        let lits = [
            nat(0),
            Literal::LitWord64(0),
            Literal::LitFloat(0.0),
            string(""),
            ch('\0'),
        ];
        for w in lits.windows(2) {
            assert!(w[0] < w[1], "{:?} should sort before {:?}", w[0], w[1]);
        }
    }

    /* ---------------------------------------------------------------- */
    /* KillRange                                                          */
    /* ---------------------------------------------------------------- */

    #[test]
    fn kill_range_is_identity_on_range_free_variants() {
        let lit = string("unchanged");
        assert_eq!(lit.clone().kill_range(), lit);
        let lit = nat(42);
        assert_eq!(lit.clone().kill_range(), lit);
        let lit = Literal::LitFloat(1.5);
        assert_eq!(lit.clone().kill_range(), lit);
        let lit = ch('x');
        assert_eq!(lit.clone().kill_range(), lit);
        let lit = Literal::LitChar(0xD800);
        assert_eq!(lit.clone().kill_range(), lit);
    }

    /* ---------------------------------------------------------------- */
    /* Display                                                            */
    /* ---------------------------------------------------------------- */

    #[test]
    fn display_escapes_quotes_backslashes_and_controls() {
        assert_eq!(string("a\"b").to_string(), "\"a\\\"b\"");
        assert_eq!(string("a\\b").to_string(), "\"a\\\\b\"");
        assert_eq!(string("a\nb").to_string(), "\"a\\nb\"");
        assert_eq!(string("plain").to_string(), "\"plain\"");
    }

    #[test]
    fn display_renders_char_literals() {
        assert_eq!(ch('x').to_string(), "'x'");
        assert_eq!(ch('\n').to_string(), "'\\n'");
    }

    #[test]
    fn display_renders_an_unpaired_surrogate_as_a_decimal_escape() {
        // `showLitChar`'s `c > '\DEL'` clause: a backslash and the decimal
        // code point. 0xD800 == 55296. See `render_lit_char`'s documentation.
        assert_eq!(Literal::LitChar(0xD800).to_string(), "'\\55296'");
        assert_eq!(Literal::LitChar(0xDFFF).to_string(), "'\\57343'");
        // A non-surrogate code point above DEL takes the very same clause,
        // which is what makes the surrogate branch a lifting of existing
        // behaviour rather than an invention. (U+0080 rather than, say,
        // U+10FFFF because `is_print` here is the `char::is_control`
        // approximation documented on that function, which only classifies
        // category Cc as unprintable.)
        assert_eq!(ch('\u{80}').to_string(), "'\\128'");
    }

    #[test]
    fn display_protects_a_decimal_escape_from_a_following_digit() {
        // `protectEsc isDigit`: "\55296" followed by a literal '7' would read
        // back as one 6-digit numeral, so upstream inserts the empty escape.
        // (Only reachable through a *string*, since a char literal is always
        // followed by the closing quote.)
        assert_eq!(string("\u{80}7").to_string(), "\"\\128\\&7\"");
    }

    #[test]
    fn display_renders_nat_and_float() {
        assert_eq!(nat(42).to_string(), "42");
        assert_eq!(Literal::LitFloat(3.5).to_string(), "3.5");
    }
}
