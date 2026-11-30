//! Eta-equality, record directives, and the data/record distinction.

use super::aspect::Induction;
use super::support::{Boolean, IsBool, Null};
use crate::position::{fuse_ranges, HasRange, KillRange, Range};

/* -------------------------------------------------------------------------- */
/* Eta-equality                                                               */
/* -------------------------------------------------------------------------- */

/// Does a record come with eta-equality?
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum HasEta<A> {
    YesEta,
    NoEta(A),
}

/// Eta-equality without recording which matching is allowed.
///
/// # Deviation from the Haskell original
///
/// Upstream has three names: the parametrised `HasEta' a`, `HasEta =
/// HasEta' PatternOrCopattern` and `HasEta0 = HasEta' ()`.  The base type takes
/// the name `HasEta` here (the porting rules map `Foo' a` to `Foo<A>`), so the
/// first alias would collide and is dropped: write
/// `HasEta<PatternOrCopattern>` where the Haskell says `HasEta`.
///
/// Pattern and copattern matching are both allowed in the presence of eta.  In
/// its absence we have to choose whether to allow matching on the constructor
/// or copattern matching with the projections: having both breaks subject
/// reduction (issue #4560).
pub type HasEta0 = HasEta<()>;

impl<A> HasEta<A> {
    /// `fmap`.
    pub fn map<B>(self, f: impl FnOnce(A) -> B) -> HasEta<B> {
        match self {
            HasEta::YesEta => HasEta::YesEta,
            HasEta::NoEta(a) => HasEta::NoEta(f(a)),
        }
    }
}

impl<A: HasRange> HasRange for HasEta<A> {
    fn range(&self) -> Range {
        match self {
            HasEta::YesEta => Range::None,
            HasEta::NoEta(a) => a.range(),
        }
    }
}

impl<A: KillRange> KillRange for HasEta<A> {
    fn kill_range(self) -> Self {
        self.map(KillRange::kill_range)
    }
}

/// For a record without eta, which type of matching do we allow?
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum PatternOrCopattern {
    /// Can match on the record constructor.
    PatternMatching,
    /// Can copattern match using the projections.  (Default.)
    #[default]
    CopatternMatching,
}

impl PatternOrCopattern {
    pub const ALL: [PatternOrCopattern; 2] = [
        PatternOrCopattern::PatternMatching,
        PatternOrCopattern::CopatternMatching,
    ];
}

impl HasRange for PatternOrCopattern {
    fn range(&self) -> Range {
        Range::None
    }
}

impl KillRange for PatternOrCopattern {
    fn kill_range(self) -> Self {
        self
    }
}

/// Can we pattern match on the record constructor?
pub trait PatternMatchingAllowed {
    fn pattern_matching_allowed(&self) -> bool;
}

impl PatternMatchingAllowed for PatternOrCopattern {
    fn pattern_matching_allowed(&self) -> bool {
        *self == PatternOrCopattern::PatternMatching
    }
}

impl PatternMatchingAllowed for HasEta<PatternOrCopattern> {
    fn pattern_matching_allowed(&self) -> bool {
        match self {
            HasEta::YesEta => true,
            HasEta::NoEta(p) => p.pattern_matching_allowed(),
        }
    }
}

impl PatternMatchingAllowed for Induction {
    fn pattern_matching_allowed(&self) -> bool {
        *self == Induction::Inductive
    }
}

/// Can we construct a record by copattern matching?
pub trait CopatternMatchingAllowed {
    fn copattern_matching_allowed(&self) -> bool;
}

impl CopatternMatchingAllowed for PatternOrCopattern {
    fn copattern_matching_allowed(&self) -> bool {
        *self == PatternOrCopattern::CopatternMatching
    }
}

impl CopatternMatchingAllowed for HasEta<PatternOrCopattern> {
    fn copattern_matching_allowed(&self) -> bool {
        match self {
            HasEta::YesEta => true,
            HasEta::NoEta(p) => p.copattern_matching_allowed(),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Data or record                                                             */
/* -------------------------------------------------------------------------- */

/// Is this a data type or a record type?
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DataOrRecord<P> {
    IsData,
    IsRecord(P),
}

/// The data/record distinction without the matching information.
///
/// # Deviation from the Haskell original
///
/// As for `HasEta`, the unparametrised alias `DataOrRecord = DataOrRecord'
/// PatternOrCopattern` collides with the name of the base type and is dropped;
/// write `DataOrRecord<PatternOrCopattern>` for it.  `DataOrRecord_` keeps its
/// upstream meaning.
pub type DataOrRecord_ = DataOrRecord<()>;

/// `DataOrRecordEta`: the distinction together with a forced-eta flag.
pub type DataOrRecordEta = DataOrRecord<ForceRecordEta>;

/// The `IsRecord_` pattern synonym.
pub const IS_RECORD_: DataOrRecord_ = DataOrRecord::IsRecord(());

impl<A> DataOrRecord<A> {
    /// `fmap`.
    pub fn map<B>(self, f: impl FnOnce(A) -> B) -> DataOrRecord<B> {
        match self {
            DataOrRecord::IsData => DataOrRecord::IsData,
            DataOrRecord::IsRecord(a) => DataOrRecord::IsRecord(f(a)),
        }
    }
}

impl<A: KillRange> KillRange for DataOrRecord<A> {
    fn kill_range(self) -> Self {
        self.map(KillRange::kill_range)
    }
}

/* -------------------------------------------------------------------------- */
/* Forced eta                                                                 */
/* -------------------------------------------------------------------------- */

/// Force a record type to have eta equality?  (Default is no.)
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum ForceRecordEta {
    YesForceRecordEta,
    #[default]
    NoForceRecordEta,
}

impl ForceRecordEta {
    pub const ALL: [ForceRecordEta; 2] = [
        ForceRecordEta::YesForceRecordEta,
        ForceRecordEta::NoForceRecordEta,
    ];

    /// Disjunction: `YesForceRecordEta` is absorbing.
    pub fn append(self, other: ForceRecordEta) -> ForceRecordEta {
        match self {
            ForceRecordEta::YesForceRecordEta => ForceRecordEta::YesForceRecordEta,
            ForceRecordEta::NoForceRecordEta => other,
        }
    }
}

impl Null for ForceRecordEta {
    fn null(&self) -> bool {
        matches!(self, ForceRecordEta::NoForceRecordEta)
    }
}

impl KillRange for ForceRecordEta {
    fn kill_range(self) -> Self {
        self
    }
}

impl Boolean for DataOrRecord_ {
    fn from_bool(b: bool) -> Self {
        if b {
            DataOrRecord::IsData
        } else {
            IS_RECORD_
        }
    }
}

impl IsBool for DataOrRecord_ {
    fn to_bool(&self) -> bool {
        matches!(self, DataOrRecord::IsData)
    }
}

impl PatternMatchingAllowed for DataOrRecord<PatternOrCopattern> {
    fn pattern_matching_allowed(&self) -> bool {
        match self {
            DataOrRecord::IsData => true,
            DataOrRecord::IsRecord(p) => p.pattern_matching_allowed(),
        }
    }
}

impl CopatternMatchingAllowed for DataOrRecord<PatternOrCopattern> {
    fn copattern_matching_allowed(&self) -> bool {
        match self {
            DataOrRecord::IsData => false,
            DataOrRecord::IsRecord(p) => p.copattern_matching_allowed(),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Record directives                                                          */
/* -------------------------------------------------------------------------- */

/// The directives that can appear in a record declaration, before the fields.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct RecordDirectives<A> {
    pub inductive: Option<super::ranged::Ranged<Induction>>,
    pub has_eta: Option<super::ranged::Ranged<HasEta0>>,
    pub pattern: Option<Range>,
    pub constructor: A,
}

/// `emptyRecordDirectives`.
pub fn empty_record_directives<A: Null>() -> RecordDirectives<A> {
    RecordDirectives {
        inductive: None,
        has_eta: None,
        pattern: None,
        constructor: A::empty(),
    }
}

impl<A: Null> Null for RecordDirectives<A> {
    fn null(&self) -> bool {
        self.inductive.is_none()
            && self.has_eta.is_none()
            && self.pattern.is_none()
            && self.constructor.null()
    }
}

impl<A> RecordDirectives<A> {
    /// `fmap`.
    pub fn map<B>(self, f: impl FnOnce(A) -> B) -> RecordDirectives<B> {
        RecordDirectives {
            inductive: self.inductive,
            has_eta: self.has_eta,
            pattern: self.pattern,
            constructor: f(self.constructor),
        }
    }
}

impl<A: HasRange> HasRange for RecordDirectives<A> {
    fn range(&self) -> Range {
        fuse_ranges([
            self.inductive.range(),
            self.has_eta.range(),
            self.pattern.range(),
            self.constructor.range(),
        ])
    }
}

impl<A: KillRange> KillRange for RecordDirectives<A> {
    fn kill_range(self) -> Self {
        RecordDirectives {
            inductive: self.inductive.kill_range(),
            has_eta: self.has_eta.kill_range(),
            pattern: self.pattern.kill_range(),
            constructor: self.constructor.kill_range(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn eta_allows_both_kinds_of_matching() {
        let e: HasEta<PatternOrCopattern> = HasEta::YesEta;
        assert!(e.pattern_matching_allowed());
        assert!(e.copattern_matching_allowed());
    }

    #[test]
    fn without_eta_exactly_one_kind_of_matching_is_allowed() {
        for p in PatternOrCopattern::ALL {
            let e: HasEta<PatternOrCopattern> = HasEta::NoEta(p);
            assert_ne!(
                e.pattern_matching_allowed(),
                e.copattern_matching_allowed(),
                "{p:?}"
            );
        }
        assert_eq!(PatternOrCopattern::default(), PatternOrCopattern::CopatternMatching);
    }

    #[test]
    fn data_types_can_be_pattern_matched_but_not_copattern_matched() {
        let d: DataOrRecord<PatternOrCopattern> = DataOrRecord::IsData;
        assert!(d.pattern_matching_allowed());
        assert!(!d.copattern_matching_allowed());
        let r: DataOrRecord<PatternOrCopattern> =
            DataOrRecord::IsRecord(PatternOrCopattern::CopatternMatching);
        assert!(!r.pattern_matching_allowed());
        assert!(r.copattern_matching_allowed());
    }

    #[test]
    fn the_bare_data_or_record_is_a_boolean() {
        assert_eq!(DataOrRecord_::from_bool(true), DataOrRecord::IsData);
        assert_eq!(DataOrRecord_::from_bool(false), IS_RECORD_);
        assert!(DataOrRecord::IsData.to_bool());
        assert!(!IS_RECORD_.to_bool());
    }

    #[test]
    fn only_inductive_types_can_be_pattern_matched() {
        assert!(Induction::Inductive.pattern_matching_allowed());
        assert!(!Induction::CoInductive.pattern_matching_allowed());
    }

    #[test]
    fn forcing_eta_is_a_disjunction_with_unit_no() {
        use ForceRecordEta::*;
        assert_eq!(NoForceRecordEta.append(YesForceRecordEta), YesForceRecordEta);
        assert_eq!(YesForceRecordEta.append(NoForceRecordEta), YesForceRecordEta);
        assert_eq!(NoForceRecordEta.append(NoForceRecordEta), NoForceRecordEta);
        assert_eq!(ForceRecordEta::default(), NoForceRecordEta);
        assert!(NoForceRecordEta.null());
        let e: DataOrRecordEta = DataOrRecord::IsRecord(YesForceRecordEta);
        assert_eq!(e.kill_range(), e);
    }

    #[test]
    fn empty_record_directives_are_null() {
        let d: RecordDirectives<Option<u8>> = empty_record_directives();
        assert!(d.null());
        let d = RecordDirectives {
            pattern: Some(Range::None),
            ..empty_record_directives::<Option<u8>>()
        };
        assert!(!d.null());
    }
}
