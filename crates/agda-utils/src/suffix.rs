//! Mirrors `Agda.Utils.Suffix`.
//!
//! Agda invents fresh names by appending a suffix to an existing one —
//! `x`, then `x₁`, `x₂`, ... (subscript digits) when disambiguating shadowed
//! names, or `x'`, `x''`, ... (primes) in other contexts, or plain `x1`,
//! `x2`, ... for names read back from an interface. [`suffix_view`] parses
//! whichever of these trails off the end of an identifier, and
//! [`render_suffix`]/[`add_suffix`] print it back. Getting the Unicode
//! subscript-digit handling exactly right matters: it shows up verbatim in a
//! large number of golden test outputs.
//!
//! # Deviation from the Haskell original
//!
//! `Suffix`'s payload is `Integer` upstream (arbitrary precision) because a
//! pathological input could in principle demand an unboundedly large
//! disambiguation count. We use `u64` instead: reaching `u64::MAX` would
//! require more shadowing occurrences of one name than there are atoms in the
//! observable universe, so the difference is unobservable in practice, and it
//! avoids pulling in a bignum dependency for a hot path (`suffix_view` runs on
//! every scope lookup that might shadow). If this ever needs revisiting, the
//! fix is confined to this file: swap `u64` for a bignum type in `Suffix` and
//! `renderSuffix`'s digit-to-string step.

use crate::impossible;

/// Is `c` one of the subscript digits `'₀'`-`'₉'`?
#[inline]
pub fn is_subscript_digit(c: char) -> bool {
    ('₀'..='₉').contains(&c)
}

/// Convert `'0'`-`'9'` to `'₀'`-`'₉'`.
///
/// # Panics
/// Panics (via [`impossible!`]) if `d` is not an ASCII digit, mirroring
/// upstream's `__IMPOSSIBLE__` on the same precondition.
pub fn to_subscript_digit(d: char) -> char {
    if d.is_ascii_digit() {
        let offset = d as u32 - '0' as u32;
        char::from_u32('₀' as u32 + offset).unwrap()
    } else {
        impossible!()
    }
}

/// Convert `'₀'`-`'₉'` to `'0'`-`'9'`.
///
/// # Panics
/// Panics (via [`impossible!`]) if `d` is not a subscript digit, mirroring
/// upstream's `__IMPOSSIBLE__` on the same precondition.
pub fn from_subscript_digit(d: char) -> char {
    if is_subscript_digit(d) {
        let offset = d as u32 - '₀' as u32;
        char::from_u32('0' as u32 + offset).unwrap()
    } else {
        impossible!()
    }
}

/// Classification of an identifier's trailing suffix.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Suffix {
    /// The identifier ends in this many primes (`'`).
    Prime(u64),
    /// The identifier ends in this number, in ordinary digits.
    Index(u64),
    /// The identifier ends in this number, in subscript digits.
    Subscript(u64),
}

impl Suffix {
    /// Increase the suffix by one, keeping its kind.
    pub fn next(self) -> Suffix {
        match self {
            Suffix::Prime(i) => Suffix::Prime(i + 1),
            Suffix::Index(i) => Suffix::Index(i + 1),
            Suffix::Subscript(i) => Suffix::Subscript(i + 1),
        }
    }
}

/// `nextSuffix` as a free function, for parity with the Haskell name.
pub fn next_suffix(s: Suffix) -> Suffix {
    s.next()
}

/// Split an identifier into a base and its trailing suffix, if any.
///
/// The longest trailing run of primes is preferred over digits, which is
/// preferred over subscript digits — matching upstream, which tries them in
/// that order and stops at the first that matches a non-empty run at the very
/// end of the string.
pub fn suffix_view(s: &str) -> (String, Option<Suffix>) {
    let chars: Vec<char> = s.chars().collect();
    let n = chars.len();

    // The length of the maximal trailing run of characters satisfying `pred`.
    let trailing_run = |pred: fn(char) -> bool| -> usize {
        let mut j = n;
        while j > 0 && pred(chars[j - 1]) {
            j -= 1;
        }
        n - j
    };

    let primes = trailing_run(|c| c == '\'');
    if primes > 0 {
        let base: String = chars[..n - primes].iter().collect();
        return (base, Some(Suffix::Prime(primes as u64)));
    }

    let digits = trailing_run(|c| c.is_ascii_digit());
    if digits > 0 {
        let run: String = chars[n - digits..].iter().collect();
        let base: String = chars[..n - digits].iter().collect();
        return (base, Some(Suffix::Index(run.parse().unwrap())));
    }

    let subscripts = trailing_run(is_subscript_digit);
    if subscripts > 0 {
        let run: String = chars[n - subscripts..]
            .iter()
            .copied()
            .map(from_subscript_digit)
            .collect();
        let base: String = chars[..n - subscripts].iter().collect();
        return (base, Some(Suffix::Subscript(run.parse().unwrap())));
    }

    (s.to_string(), None)
}

/// Render a suffix as text.
pub fn render_suffix(suffix: Suffix) -> String {
    match suffix {
        Suffix::Prime(n) => "'".repeat(n as usize),
        Suffix::Index(i) => i.to_string(),
        Suffix::Subscript(i) => i.to_string().chars().map(to_subscript_digit).collect(),
    }
}

/// Append a suffix's rendering to a string.
pub fn add_suffix(str: &str, suffix: Suffix) -> String {
    let mut out = str.to_string();
    out.push_str(&render_suffix(suffix));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn subscript_digit_round_trips() {
        for d in '0'..='9' {
            assert_eq!(from_subscript_digit(to_subscript_digit(d)), d);
        }
        assert!(is_subscript_digit('₀'));
        assert!(is_subscript_digit('₉'));
        assert!(!is_subscript_digit('0'));
        assert!(!is_subscript_digit('a'));
    }

    #[test]
    fn views_primes() {
        assert_eq!(suffix_view("x"), ("x".to_string(), None));
        assert_eq!(suffix_view("x'"), ("x".to_string(), Some(Suffix::Prime(1))));
        assert_eq!(
            suffix_view("x'''"),
            ("x".to_string(), Some(Suffix::Prime(3)))
        );
    }

    #[test]
    fn views_ordinary_digits() {
        assert_eq!(
            suffix_view("x12"),
            ("x".to_string(), Some(Suffix::Index(12)))
        );
        assert_eq!(
            suffix_view("x007"),
            ("x".to_string(), Some(Suffix::Index(7)))
        );
        // A name that is *only* digits still has an (empty) base.
        assert_eq!(suffix_view("42"), ("".to_string(), Some(Suffix::Index(42))));
    }

    #[test]
    fn views_subscript_digits() {
        assert_eq!(
            suffix_view("x₁₂"),
            ("x".to_string(), Some(Suffix::Subscript(12)))
        );
        assert_eq!(
            suffix_view("x₀"),
            ("x".to_string(), Some(Suffix::Subscript(0)))
        );
    }

    #[test]
    fn base_names_with_unicode_are_preserved() {
        // The base itself may contain non-ASCII (e.g. a name already using
        // subscripts internally is not our concern here, only the trailing
        // run is); check we don't mis-slice on char boundaries.
        assert_eq!(
            suffix_view("λ₁"),
            ("λ".to_string(), Some(Suffix::Subscript(1)))
        );
    }

    #[test]
    fn render_and_add_suffix() {
        assert_eq!(render_suffix(Suffix::Prime(2)), "''");
        assert_eq!(render_suffix(Suffix::Index(3)), "3");
        assert_eq!(render_suffix(Suffix::Subscript(10)), "₁₀");
        assert_eq!(add_suffix("x", Suffix::Subscript(1)), "x₁");
        assert_eq!(add_suffix("x", Suffix::Prime(1)), "x'");
    }

    #[test]
    fn next_suffix_increments_the_payload() {
        assert_eq!(Suffix::Index(1).next(), Suffix::Index(2));
        assert_eq!(Suffix::Prime(0).next(), Suffix::Prime(1));
        assert_eq!(Suffix::Subscript(9).next(), Suffix::Subscript(10));
        assert_eq!(next_suffix(Suffix::Index(1)), Suffix::Index(2));
    }

    #[test]
    fn suffix_view_then_add_suffix_round_trips() {
        // Not tested with a leading-zero numeric suffix (e.g. "baz₀₉"):
        // parsing a run of digits into an `Integer`/`u64` and rendering it
        // back loses leading zeros by design, upstream included
        // (`read "09" == (9 :: Integer)`), so that case is not a round trip.
        for name in ["x", "x'", "x12", "x₁₂", "foo'''", "bar99", "baz₉"] {
            let (base, suf) = suffix_view(name);
            match suf {
                None => assert_eq!(base, name),
                Some(s) => assert_eq!(add_suffix(&base, s), name),
            }
        }
    }
}
