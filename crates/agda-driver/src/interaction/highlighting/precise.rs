//! Mirrors `Agda.Interaction.Highlighting.Precise`.
//!
//! The types used for precise syntax highlighting.  [`Aspect`], [`NameKind`],
//! [`OtherAspect`], [`Aspects`], [`DefinitionSite`] and [`TokenBased`] are
//! `Agda.Syntax.Common.Aspect`'s and are re-exported here, exactly as the
//! Haskell module re-exports them; what this module adds is the *merging*
//! (`Semigroup`) behaviour and the [`HighlightingInfo`] container.
//!
//! # Deviation from the Haskell original
//!
//! Upstream `HighlightingInfo` is `RangeMap Aspects` from
//! `Agda.Utils.RangeMap`, which is not ported: `agda-utils` explicitly defers
//! it ("a smaller follow-up once highlighting exists" — see the deferral list
//! in `agda-utils/src/lib.rs`).  [`HighlightingInfo`] here is the same
//! abstract value — a finite map from source positions to [`Aspects`],
//! represented by a list of non-overlapping, non-empty, ascending
//! `(Range, Aspects)` pairs, which is exactly `RangeMap`'s representation and
//! invariant — with only the operations this crate needs.  When
//! `agda_utils::range_map` lands, make [`HighlightingInfo`] an alias for
//! `RangeMap<Aspects>` and delete the body here; the public surface used by
//! [`super::emacs`] and [`super::json`] is just
//! [`HighlightingInfo::to_list`], so nothing else has to change.
//!
//! The `DelayedMerge`/`RangePair`/`PositionMap` builder representations are
//! *not* ported.  They exist upstream purely as a performance measure for the
//! producer (`Agda.Interaction.Highlighting.Generate`, which runs inside the
//! type checker and is not ported), and porting a builder with no producer
//! would be untestable dead weight.  [`HighlightingInfo::several`] and
//! [`HighlightingInfo::merge`] go straight to the `RangeMap` representation
//! instead, and reproduce `RangeMap`'s `insert` exactly -- including its
//! refusal to coalesce abutting ranges with equal values, which is observable
//! in the Emacs transcripts.

use agda_syntax::abstract_syntax::name::KindOfName;
use agda_syntax::common::aspect::{Induction, NameKind};
use agda_utils::range::{Range, Ranges};

pub use agda_syntax::common::aspect::{Aspects, DefinitionSite, OtherAspect, TokenBased};

/* -------------------------------------------------------------------------- */
/* Merging                                                                    */
/* -------------------------------------------------------------------------- */

/// `instance Semigroup TokenBased`: `NotOnlyTokenBased` wins.
pub fn merge_token_based(b1: TokenBased, b2: TokenBased) -> TokenBased {
    match b1 {
        TokenBased::NotOnlyTokenBased => b1,
        TokenBased::TokenBased => b2,
    }
}

/// `instance Semigroup DefinitionSite`: the left one wins.
pub fn merge_definition_site(d1: DefinitionSite, _d2: DefinitionSite) -> DefinitionSite {
    d1
}

/// `mergeAspects`, the `Semigroup Aspects` instance.
pub fn merge_aspects(m1: &Aspects, m2: &Aspects) -> Aspects {
    Aspects {
        aspect: match (&m1.aspect, &m2.aspect) {
            (Some(a), Some(b)) => Some(a.union(b)),
            (Some(a), None) => Some(a.clone()),
            (None, b) => b.clone(),
        },
        other_aspects: m1
            .other_aspects
            .union(&m2.other_aspects)
            .copied()
            .collect(),
        note: match (m1.note.as_str(), m2.note.as_str()) {
            (n1, "") => n1.to_string(),
            ("", n2) => n2.to_string(),
            (n1, n2) if n1 == n2 => n1.to_string(),
            (n1, n2) => format!("{}----\n{}", add_final_newline(n1), n2),
        },
        definition_site: match (&m1.definition_site, &m2.definition_site) {
            (Some(d1), Some(d2)) => Some(merge_definition_site(d1.clone(), d2.clone())),
            (Some(d), None) => Some(d.clone()),
            (None, d) => d.clone(),
        },
        token_based: merge_token_based(m1.token_based, m2.token_based),
    }
}

/// `Agda.Utils.String.addFinalNewLine`.
fn add_final_newline(s: &str) -> String {
    if s.ends_with('\n') {
        s.to_string()
    } else {
        format!("{s}\n")
    }
}

/* -------------------------------------------------------------------------- */
/* Creation                                                                   */
/* -------------------------------------------------------------------------- */

/// `parserBased`: a variant of `mempty` with `tokenBased` set to
/// `NotOnlyTokenBased`.
pub fn parser_based() -> Aspects {
    Aspects {
        token_based: TokenBased::NotOnlyTokenBased,
        ..Aspects::default()
    }
}

/// `kindOfNameToNameKind`: the scope checker's classification, as a
/// highlighting [`NameKind`].
pub fn kind_of_name_to_name_kind(k: KindOfName) -> NameKind {
    match k {
        // `Inductive` is the `Constructor` default, overwritten by
        // `CoInductive`.
        KindOfName::ConName => NameKind::Constructor(Induction::Inductive),
        KindOfName::CoConName => NameKind::Constructor(Induction::CoInductive),
        KindOfName::FldName => NameKind::Field,
        KindOfName::PatternSynName => NameKind::Constructor(Induction::Inductive),
        KindOfName::GeneralizeName => NameKind::Generalizable,
        KindOfName::DisallowedGeneralizeName => NameKind::Generalizable,
        KindOfName::MacroName => NameKind::Macro,
        KindOfName::QuotableName => NameKind::Function,
        KindOfName::DataName => NameKind::Datatype,
        KindOfName::RecName => NameKind::Record,
        KindOfName::FunName => NameKind::Function,
        KindOfName::AxiomName => NameKind::Postulate,
        KindOfName::PrimName => NameKind::Primitive,
        KindOfName::OtherDefName => NameKind::Function,
    }
}

/// `Agda.Utils.RangeMap.insert`: put `m` on every position of `r`, combining
/// with whatever is there already.
///
/// Upstream's doc comment is load-bearing: *"No attempt is made to merge
/// adjacent ranges with equal values."*  Two abutting ranges carrying the same
/// [`Aspects`] stay two entries, and the Emacs encoder prints two annotations.
///
/// `flipped` is the difference between `insert (<>)` and `insert (flip (<>))`:
/// the inserted value is `combine`'s first argument upstream, so the flag says
/// whether the *inserted* value is the left operand of [`merge_aspects`].
///
/// # Deviation from the Haskell original
///
/// Upstream recurses on the not-yet-inserted tail of `r`; here that is a
/// `loop`, because the recursion depth is one step per overlapping entry and
/// the number of entries is a function of the file being highlighted.
fn insert_range(
    f: &mut std::collections::BTreeMap<i64, (i64, Aspects)>,
    mut r: Range,
    m: &Aspects,
    flipped: bool,
) {
    use std::cmp::Ordering::{Equal, Greater, Less};

    let combine = |new: &Aspects, old: &Aspects| {
        if flipped {
            merge_aspects(old, new)
        } else {
            merge_aspects(new, old)
        }
    };

    loop {
        // `| null r = RangeMap f`
        if r.to <= r.from {
            return;
        }

        // `(smaller, equal, larger) = Map.splitLookup (from r) f`
        if let Some((p, m_old)) = f.get(&r.from).cloned() {
            match r.to.cmp(&p) {
                // The range r matches exactly.
                Equal => {
                    f.insert(r.from, (p, combine(m, &m_old)));
                    return;
                }
                // The range r is strictly shorter.
                Less => {
                    f.insert(r.from, (r.to, combine(m, &m_old)));
                    f.insert(r.to, (p, m_old));
                    return;
                }
                // The range r is strictly longer.  Continue with its tail.
                Greater => {
                    f.insert(r.from, (p, combine(m, &m_old)));
                    r = Range { from: p, to: r.to };
                    continue;
                }
            }
        }

        let overlap_left = f
            .range(..r.from)
            .next_back()
            .map(|(k, v)| (*k, v.clone()))
            .filter(|(_, (to, _))| r.from < *to);
        let overlap_right = f
            .range(r.from + 1..)
            .next()
            .map(|(k, _)| *k)
            .filter(|p| *p < r.to);

        match (overlap_left, overlap_right) {
            // No overlap.
            (None, None) => {
                f.insert(r.from, (r.to, m.clone()));
                return;
            }
            // Overlap on the right.  Continue with the tail.
            (None, Some(p)) => {
                f.insert(r.from, (p, m.clone()));
                r = Range { from: p, to: r.to };
                continue;
            }
            // Overlap on both sides.  Continue with the tail.
            (Some((p1, (p2, m_old))), Some(p3)) => {
                f.insert(p1, (r.from, m_old.clone()));
                f.insert(r.from, (p2, combine(m, &m_old)));
                // If the left range ends exactly where the right one starts
                // there is no gap to fill.
                if p2 != p3 {
                    f.insert(p2, (p3, m.clone()));
                }
                r = Range { from: p3, to: r.to };
                continue;
            }
            (Some((p1, (p2, m_old))), None) => {
                f.insert(p1, (r.from, m_old.clone()));
                match p2.cmp(&r.to) {
                    // The left range ends before r.
                    Less => {
                        f.insert(r.from, (p2, combine(m, &m_old)));
                        f.insert(p2, (r.to, m.clone()));
                    }
                    // The left range ends where r ends.
                    Equal => {
                        f.insert(r.from, (r.to, combine(m, &m_old)));
                    }
                    // The left range ends after r.
                    Greater => {
                        f.insert(r.from, (r.to, combine(m, &m_old)));
                        f.insert(r.to, (p2, m_old));
                    }
                }
                return;
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Highlighting information                                                   */
/* -------------------------------------------------------------------------- */

/// `HighlightingInfo = RangeMap Aspects`: syntax highlighting information.
///
/// The first position in a file has number 1.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HighlightingInfo {
    /// Non-overlapping, non-empty, ascending ranges with their aspects.
    entries: Vec<(Range, Aspects)>,
}

impl HighlightingInfo {
    /// `mempty`.
    pub fn new() -> HighlightingInfo {
        HighlightingInfo::default()
    }

    /// `null`.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// `toList`: the ranges and their aspects, ascending.
    pub fn to_list(&self) -> &[(Range, Aspects)] {
        &self.entries
    }

    /// `rangeMapInvariant`: the ranges are non-empty, ascending and
    /// non-overlapping, and each is a valid range.
    pub fn invariant(&self) -> bool {
        self.entries.iter().all(|(r, _)| r.invariant() && r.to > r.from)
            && self
                .entries
                .windows(2)
                .all(|w| w[0].0.to <= w[1].0.from)
    }

    /// `singleton`: all the positions covered by `rs` get `m`.
    ///
    /// `Map.fromDistinctAscList [ (from r, to r :!: m) | r <- rs, not (null r) ]`
    /// — one entry per range, *not* one per maximal run.  Two abutting ranges
    /// with the same aspects stay two entries, because `RangeMap` never
    /// coalesces; see [`HighlightingInfo::merge`].
    pub fn singleton(rs: &Ranges, m: Aspects) -> HighlightingInfo {
        HighlightingInfo {
            entries: rs
                .as_slice()
                .iter()
                .filter(|r| r.to > r.from)
                .map(|r| (*r, m.clone()))
                .collect(),
        }
    }

    /// `several`: `mconcat . map (flip singleton m)`, with the *last* value
    /// winning in the same way `RangeMap`'s `Semigroup` does.
    pub fn several(rss: impl IntoIterator<Item = Ranges>, m: Aspects) -> HighlightingInfo {
        let mut acc = HighlightingInfo::new();
        for rs in rss {
            acc = acc.merge(&HighlightingInfo::singleton(&rs, m.clone()));
        }
        acc
    }

    /// The `Semigroup` instance: positions covered by both maps get the two
    /// aspects merged with [`merge_aspects`], left first.
    ///
    /// `Agda.Utils.RangeMap`'s
    /// `f1 <> f2 | size f1 <= size f2 = foldr (uncurry $ insert (<>)) f2 (toList f1)`,
    /// and the flipped combiner the other way round.  The size test is not a
    /// micro-optimisation that can be dropped: it decides *which* map's range
    /// boundaries survive, and the boundaries are observable, because
    /// [`insert`](HighlightingInfo::insert_range) never coalesces two abutting
    /// ranges even when their values are equal.  `test/interaction/`'s
    /// `Token-highlighting-literate` is exactly that test — its golden
    /// transcript has four consecutive `(background)` entries where a
    /// coalescing merge produces one.
    pub fn merge(&self, other: &HighlightingInfo) -> HighlightingInfo {
        let (mut acc, insert, flipped) = if self.entries.len() <= other.entries.len() {
            (other.to_map(), &self.entries, false)
        } else {
            (self.to_map(), &other.entries, true)
        };
        // `foldr`: the last piece is inserted first.  The pieces of one map
        // are disjoint, so the order cannot change the result, but keeping it
        // makes the two implementations diff.
        for (r, m) in insert.iter().rev() {
            insert_range(&mut acc, *r, m, flipped);
        }
        HighlightingInfo::from_map(acc)
    }

    /// The `Map Int (Int :!: Aspects)` `RangeMap` is a newtype over: start
    /// position ↦ (end position, value).
    fn to_map(&self) -> std::collections::BTreeMap<i64, (i64, Aspects)> {
        self.entries
            .iter()
            .map(|(r, m)| (r.from, (r.to, m.clone())))
            .collect()
    }

    fn from_map(m: std::collections::BTreeMap<i64, (i64, Aspects)>) -> HighlightingInfo {
        HighlightingInfo {
            entries: m.into_iter().map(|(f, (t, a))| (Range { from: f, to: t }, a)).collect(),
        }
    }

    /// Build directly from non-overlapping, non-empty, ascending pairs.
    /// `fromNonOverlappingNonEmptyAscendingList`.
    pub fn from_non_overlapping_non_empty_ascending_list(
        entries: Vec<(Range, Aspects)>,
    ) -> HighlightingInfo {
        let info = HighlightingInfo { entries };
        debug_assert!(info.invariant());
        info
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use agda_syntax::common::aspect::Aspect;

    fn aspects(a: Aspect) -> Aspects {
        Aspects::of_aspect(a)
    }

    fn ranges(rs: &[(i64, i64)]) -> Ranges {
        Ranges::from_vec(rs.iter().map(|&(f, t)| Range { from: f, to: t }).collect()).unwrap()
    }

    #[test]
    fn a_singleton_covers_exactly_its_range() {
        let info = HighlightingInfo::singleton(&ranges(&[(1, 4)]), aspects(Aspect::Keyword));
        assert_eq!(info.to_list().len(), 1);
        assert_eq!(info.to_list()[0].0, Range { from: 1, to: 4 });
        assert!(info.invariant());
    }

    #[test]
    fn empty_ranges_contribute_nothing() {
        let info = HighlightingInfo::singleton(&ranges(&[(3, 3)]), aspects(Aspect::Keyword));
        assert!(info.is_empty());
    }

    /// `RangeMap.insert`: *"No attempt is made to merge adjacent ranges with
    /// equal values."*  This is not an implementation detail — the Emacs
    /// encoder prints one `'(from to (aspect) t)` per entry, so coalescing
    /// here changes the transcript.  `test/interaction/Token-highlighting-literate`
    /// is the case that catches it: four abutting `background` layers, four
    /// annotations in the golden file.
    #[test]
    fn merging_adjacent_equal_runs_does_not_coalesce_them() {
        let a = HighlightingInfo::singleton(&ranges(&[(1, 3)]), aspects(Aspect::Keyword));
        let b = HighlightingInfo::singleton(&ranges(&[(3, 5)]), aspects(Aspect::Keyword));
        let m = a.merge(&b);
        assert_eq!(m.to_list().len(), 2);
        assert_eq!(m.to_list()[0].0, Range { from: 1, to: 3 });
        assert_eq!(m.to_list()[1].0, Range { from: 3, to: 5 });
        assert!(m.invariant());
    }

    /// Overlap on both sides, which is the arm of `insert` with the most
    /// moving parts: `[1,10)` already carries `Keyword` in two abutting
    /// pieces, and a `Comment` over `[2,8)` has to split both.
    #[test]
    fn an_insert_that_overlaps_on_both_sides_splits_at_every_boundary() {
        let existing = HighlightingInfo::singleton(&ranges(&[(1, 5)]), aspects(Aspect::Keyword))
            .merge(&HighlightingInfo::singleton(
                &ranges(&[(5, 10)]),
                aspects(Aspect::Keyword),
            ));
        let new = HighlightingInfo::singleton(&ranges(&[(2, 8)]), aspects(Aspect::Comment));
        let m = existing.merge(&new);
        assert!(m.invariant());
        let bounds: Vec<(i64, i64)> = m.to_list().iter().map(|(r, _)| (r.from, r.to)).collect();
        assert_eq!(bounds, vec![(1, 2), (2, 5), (5, 8), (8, 10)]);
        // Every position of the original is still covered, and only the ones
        // the new range touched gained the second aspect.
        let others: Vec<bool> = m
            .to_list()
            .iter()
            .map(|(_, a)| a.aspect == Some(Aspect::Comment) || a.aspect == Some(Aspect::Keyword))
            .collect();
        assert_eq!(others, vec![true, true, true, true]);
    }

    #[test]
    fn overlapping_entries_merge_their_aspects() {
        let a = HighlightingInfo::singleton(&ranges(&[(1, 4)]), aspects(Aspect::Keyword));
        let mut other = Aspects::default();
        other.other_aspects.insert(OtherAspect::Error);
        let b = HighlightingInfo::singleton(&ranges(&[(2, 3)]), other);
        let m = a.merge(&b);
        assert!(m.invariant());
        // 1, [2], 3 -> three runs, the middle one carrying both aspects.
        assert_eq!(m.to_list().len(), 3);
        assert!(m.to_list()[1].1.other_aspects.contains(&OtherAspect::Error));
        assert_eq!(m.to_list()[1].1.aspect, Some(Aspect::Keyword));
    }

    #[test]
    fn not_only_token_based_wins_when_merging() {
        assert_eq!(
            merge_token_based(TokenBased::TokenBased, TokenBased::NotOnlyTokenBased),
            TokenBased::NotOnlyTokenBased
        );
        assert_eq!(
            merge_token_based(TokenBased::NotOnlyTokenBased, TokenBased::TokenBased),
            TokenBased::NotOnlyTokenBased
        );
        assert_eq!(
            merge_token_based(TokenBased::TokenBased, TokenBased::TokenBased),
            TokenBased::TokenBased
        );
    }

    #[test]
    fn notes_are_concatenated_with_a_separator_when_they_differ() {
        let m1 = Aspects {
            note: "a".into(),
            ..Aspects::default()
        };
        let m2 = Aspects {
            note: "b".into(),
            ..Aspects::default()
        };
        assert_eq!(merge_aspects(&m1, &m2).note, "a\n----\nb");
        assert_eq!(merge_aspects(&m1, &m1).note, "a");
        assert_eq!(merge_aspects(&m1, &Aspects::default()).note, "a");
        assert_eq!(merge_aspects(&Aspects::default(), &m2).note, "b");
    }

    #[test]
    fn parser_based_aspects_are_not_token_based() {
        assert_eq!(parser_based().token_based, TokenBased::NotOnlyTokenBased);
    }

    #[test]
    fn constructors_keep_their_induction() {
        assert_eq!(
            kind_of_name_to_name_kind(KindOfName::ConName),
            NameKind::Constructor(Induction::Inductive)
        );
        assert_eq!(
            kind_of_name_to_name_kind(KindOfName::CoConName),
            NameKind::Constructor(Induction::CoInductive)
        );
        // A pattern synonym is highlighted as an inductive constructor.
        assert_eq!(
            kind_of_name_to_name_kind(KindOfName::PatternSynName),
            NameKind::Constructor(Induction::Inductive)
        );
    }
}
