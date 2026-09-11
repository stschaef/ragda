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
//! [`HighlightingInfo::merge`] give the same results.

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
    pub fn singleton(rs: &Ranges, m: Aspects) -> HighlightingInfo {
        let mut info = HighlightingInfo::new();
        for r in rs.as_slice() {
            if r.to > r.from {
                info = info.merge(&HighlightingInfo {
                    entries: vec![(*r, m.clone())],
                });
            }
        }
        info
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
    pub fn merge(&self, other: &HighlightingInfo) -> HighlightingInfo {
        // Work position-wise and re-group, which is `PositionMap`'s strategy
        // upstream and is obviously correct; highlighting maps are built once
        // per file, so the simple thing is the right thing here.
        let mut positions: std::collections::BTreeMap<i64, Aspects> = std::collections::BTreeMap::new();
        for (r, m) in &self.entries {
            for p in r.to_positions() {
                positions.insert(p, m.clone());
            }
        }
        for (r, m) in &other.entries {
            for p in r.to_positions() {
                match positions.entry(p) {
                    std::collections::btree_map::Entry::Occupied(mut e) => {
                        let merged = merge_aspects(e.get(), m);
                        e.insert(merged);
                    }
                    std::collections::btree_map::Entry::Vacant(e) => {
                        e.insert(m.clone());
                    }
                }
            }
        }
        HighlightingInfo::from_positions(positions)
    }

    /// Group a position map into maximal runs of equal aspects.
    fn from_positions(
        positions: std::collections::BTreeMap<i64, Aspects>,
    ) -> HighlightingInfo {
        let mut entries: Vec<(Range, Aspects)> = Vec::new();
        for (p, m) in positions {
            match entries.last_mut() {
                Some((r, m0)) if r.to == p && *m0 == m => r.to = p + 1,
                _ => entries.push((Range { from: p, to: p + 1 }, m)),
            }
        }
        HighlightingInfo { entries }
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

    #[test]
    fn merging_adjacent_equal_runs_coalesces_them() {
        let a = HighlightingInfo::singleton(&ranges(&[(1, 3)]), aspects(Aspect::Keyword));
        let b = HighlightingInfo::singleton(&ranges(&[(3, 5)]), aspects(Aspect::Keyword));
        let m = a.merge(&b);
        assert_eq!(m.to_list().len(), 1);
        assert_eq!(m.to_list()[0].0, Range { from: 1, to: 5 });
        assert!(m.invariant());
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
