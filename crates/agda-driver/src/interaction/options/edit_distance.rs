//! A restricted (optimal string alignment) edit distance, used to suggest
//! corrections for unrecognised `--flag` names and `--profile=` values.
//!
//! # Deviation from the Haskell original
//!
//! Upstream calls `Text.EditDistance.restrictedDamerauLevenshteinDistance`
//! from the `edit-distance` package with `defaultEditCosts` (every
//! insertion, deletion, substitution and adjacent transposition costs 1).
//! That package is not part of this port; this module reimplements the same
//! metric — "restricted" (a.k.a. optimal string alignment) Damerau-Levenshtein,
//! which differs from true Damerau-Levenshtein in that no substring may be
//! edited more than once (so `"ca"` to `"abc"` is 3, not 2). This is exactly
//! what upstream computes, and is the metric `getOptSimple`'s "did you mean"
//! suggestions and `Agda.Interaction.Options.ProfileOptions.parseOpt`'s hints
//! are built on.

/// The restricted (optimal string alignment) Damerau-Levenshtein distance
/// between two strings, operating on `char`s.
///
/// `restrictedDamerauLevenshteinDistance defaultEditCosts`.
pub fn restricted_damerau_levenshtein_distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    let (n, m) = (a.len(), b.len());

    // `d[i][j]` = distance between `a[..i]` and `b[..j]`.
    let mut d = vec![vec![0usize; m + 1]; n + 1];
    for (i, row) in d.iter_mut().enumerate() {
        row[0] = i;
    }
    for j in 0..=m {
        d[0][j] = j;
    }

    for i in 1..=n {
        for j in 1..=m {
            let cost = if a[i - 1] == b[j - 1] { 0 } else { 1 };
            let mut best = (d[i - 1][j] + 1) // deletion
                .min(d[i][j - 1] + 1) // insertion
                .min(d[i - 1][j - 1] + cost); // substitution (or match)
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                best = best.min(d[i - 2][j - 2] + 1); // adjacent transposition
            }
            d[i][j] = best;
        }
    }

    d[n][m]
}

/// Is `t` within edit distance `max_dist` of `s`? Used to gate suggestions:
/// upstream's `close`/`dist` helpers in `getOptSimple` and `ProfileOptions`
/// both use a threshold of 3.
pub fn is_close(s: &str, t: &str, max_dist: usize) -> bool {
    restricted_damerau_levenshtein_distance(s, t) <= max_dist
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identical_strings_have_distance_zero() {
        assert_eq!(restricted_damerau_levenshtein_distance("safe", "safe"), 0);
    }

    #[test]
    fn single_substitution_is_distance_one() {
        assert_eq!(restricted_damerau_levenshtein_distance("safe", "cafe"), 1);
    }

    #[test]
    fn adjacent_transposition_is_distance_one() {
        assert_eq!(restricted_damerau_levenshtein_distance("ab", "ba"), 1);
    }

    #[test]
    fn restricted_variant_cannot_reuse_an_edited_substring() {
        // True Damerau-Levenshtein allows "ca" -> "ac" -> "abc" (2 edits);
        // the *restricted* variant, matching upstream, needs 3.
        assert_eq!(restricted_damerau_levenshtein_distance("ca", "abc"), 3);
    }

    #[test]
    fn typo_of_a_real_flag_name_is_close() {
        assert!(is_close("cubial", "cubical", 3));
        assert!(!is_close("completely-different", "cubical", 3));
    }
}
