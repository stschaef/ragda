//! Mirrors `Agda.Interaction.Highlighting.Range`.
//!
//! Converting source [`agda_syntax::position::Range`]s — which carry a file,
//! line and column — into the plain integer intervals the highlighting maps
//! are keyed by.
//!
//! Upstream this module is a re-export of `Agda.Utils.Range` plus the two
//! conversions; here [`agda_utils::range`] is that re-export, so only the
//! conversions live here.

use agda_syntax::position::Range as SrcRange;
use agda_utils::range::{Range, Ranges};

/// `rToR`: every interval of a source range, as an integer interval.
///
/// A source range's intervals are already ascending and non-overlapping, so
/// the [`Ranges`] invariant holds — but an interval may be *empty*
/// (`from == to`), and adjacent intervals may touch, which `Ranges::from_vec`
/// rejects.  Upstream's `Ranges` constructor performs no validation at all,
/// so the port normalises instead of failing: empty intervals are dropped and
/// touching ones are fused, which changes no highlighting.
pub fn r_to_r(r: &SrcRange) -> Ranges {
    let mut out: Vec<Range> = Vec::new();
    for i in r.intervals() {
        let from = i64::from(i.start.pos);
        let to = i64::from(i.end.pos);
        if to <= from {
            continue;
        }
        match out.last_mut() {
            Some(last) if last.to >= from => last.to = last.to.max(to),
            _ => out.push(Range { from, to }),
        }
    }
    Ranges::from_vec(out).expect("r_to_r normalises its output")
}

/// `rangeToRange`: a source range seen as one continuous interval.
pub fn range_to_range(r: &SrcRange) -> Range {
    match r.to_interval() {
        None => Range { from: 0, to: 0 },
        Some(i) => Range {
            from: i64::from(i.start.pos),
            to: i64::from(i.end.pos),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use agda_syntax::position::{Interval, Position, SrcFile};

    fn src(intervals: &[(u32, u32)]) -> SrcRange {
        SrcRange::from_intervals(
            SrcFile::NONE,
            intervals
                .iter()
                .map(|&(a, b)| Interval {
                    start: Position::new(a, 1, a),
                    end: Position::new(b, 1, b),
                })
                .collect(),
        )
    }

    #[test]
    fn the_empty_range_has_no_intervals() {
        assert!(r_to_r(&SrcRange::None).as_slice().is_empty());
        assert_eq!(range_to_range(&SrcRange::None), Range { from: 0, to: 0 });
    }

    #[test]
    fn each_interval_becomes_an_integer_range() {
        let rs = r_to_r(&src(&[(1, 4), (7, 9)]));
        assert_eq!(
            rs.as_slice(),
            [Range { from: 1, to: 4 }, Range { from: 7, to: 9 }]
        );
    }

    #[test]
    fn empty_intervals_are_dropped_and_touching_ones_fused() {
        let rs = r_to_r(&src(&[(1, 4), (4, 6), (6, 6)]));
        assert_eq!(rs.as_slice(), [Range { from: 1, to: 6 }]);
    }

    #[test]
    fn a_continuous_range_spans_first_start_to_last_end() {
        assert_eq!(
            range_to_range(&src(&[(1, 4), (7, 9)])),
            Range { from: 1, to: 9 }
        );
    }
}
