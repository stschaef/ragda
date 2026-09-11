//! The dialect policy: the one place the Agda/Mikan semantic forks live.
//!
//! # Why this exists rather than `#[cfg]`
//!
//! PORTING.md's dialect-support section settles this, and the rule is hard:
//!
//! > **Cargo features only for the 63 genuinely detachable modules** (sized
//! > types, rewriting, backends, musical coinduction).  Hard rule: a feature
//! > may gate a `pub mod` and a call site, **never a field inside a `struct`
//! > or `enum`** — otherwise rule 2 above stops holding and the trees stop
//! > diffing.
//!
//! and it explicitly rejects the alternatives:
//!
//! > Rejected, with reasons: compile-time-only features (kills the single
//! > binary and the language server, and puts `#[cfg]` inside core enums) and
//! > generic parameterisation `Term<D>` (infects all 150k lines).
//!
//! So: **the core datatypes are the union** (`Agda ∪ {CofUniv, MaskP}`), every
//! field is present in every build, and the behavioural forks are the named
//! switches below — "greppable and testable", built once and threaded through
//! [`crate::monad::state::TCState`].  Where Mikan simply deletes a field, the
//! field stays and the switch says whether anything may write to it.
//!
//! Rule 1 of the same section governs the representation side: "Enforce
//! 'always default' with a constructor, not with the type."  That is what the
//! `false` switches in [`DialectPolicy::mikan`] are for — the field exists, and
//! the policy is what keeps it at its default.
//!
//! # What a Cargo feature may still gate
//!
//! Whole modules, once they exist: `TypeChecking::Rewriting::*`,
//! `TypeChecking::SizedTypes::*`, `Compiler::*`, `Rules::Positivity`.  None of
//! them do yet, which is why `agda-tc` declares exactly one feature
//! (`arena-paranoia`) and no dialect features at all.  Add the feature when the
//! module lands, not before, and gate the `pub mod` and its call sites — never
//! a field.

/// Which dialect the checker is emulating.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Dialect {
    /// Agda 2.9.0.  The parity target.
    #[default]
    Agda,
    /// Mikan, forked from Agda master at `55c3be6c25` (2026-04-20).
    Mikan,
}

/// The named behavioural switches, one per semantic fork.
///
/// Built once by [`DialectPolicy::agda`] or [`DialectPolicy::mikan`] and then
/// read, never mutated: the checker must not change dialect mid-run.
///
/// Deliberately *not* scattered `if dialect == Mikan` tests — a call site reads
/// the switch whose name says what the fork is about, so `grep` finds every
/// place a given fork is observed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DialectPolicy {
    /// Which dialect this policy came from, for error messages and for the
    /// message catalogue's `(ErrorName, Dialect)` key.
    pub dialect: Dialect,

    /* -- sorts --------------------------------------------------------- */
    /// Is `SizeUniv` inhabited and are sized types checked?
    ///
    /// Agda: yes.  Mikan: deleted (7 files).  The `Sort::SizeUniv` variant is
    /// present either way — it is in the union — but with this off nothing
    /// constructs one and `SIZEUNIV` is not a builtin.
    pub sized_types: bool,
    /// Does `CofUniv` exist as a sort?
    ///
    /// Mikan only.  `isProp` must return `true` for it (TYPECHECKER-DESIGN §7).
    pub cof_univ: bool,
    /// Is `LockUniv` inhabited?  Agda only; Mikan keeps `LevelUniv` and
    /// `IntervalUniv`.
    pub lock_univ: bool,

    /* -- modalities ---------------------------------------------------- */
    /// Are non-default modalities accepted?
    ///
    /// Agda: yes.  Mikan: modalities, cohesion and erasure are deleted, so the
    /// five `ArgInfo` fields are all still there (rule 1) but only ever hold
    /// their defaults.
    pub modalities: bool,
    /// Is run-time erasure (`@0`, `conErased`, `conErasure`) checked?
    pub erasure: bool,
    /// Is cohesion (`@♭`) checked?
    pub cohesion: bool,
    /// Is the polarity modality checked?
    pub polarity_modality: bool,

    /* -- detachable subsystems ----------------------------------------- */
    /// Are rewrite rules accepted (`--rewriting`, `REWRITE`)?
    ///
    /// With this off, `Definition::matchable` stays empty and
    /// `Signature`'s rewrite-rule table stays empty.  Both exist regardless:
    /// `matchable` is a set per definition and is the thing §7 says is "worth
    /// dropping when rewriting is off", so the *policy* is what keeps it empty,
    /// not the absence of the field.
    pub rewriting: bool,
    /// Is the positivity checker run, and is `Definition::arg_occurrences`
    /// populated?
    ///
    /// The gate belongs here rather than on `Occurrence` or on that field:
    /// the type is shared with the termination checker and the field is part of
    /// the union.
    pub positivity: bool,
    /// Is guardedness / musical coinduction checked?
    pub guardedness: bool,
    /// Are compiler backends present (`defCompiledRep`, `funTreeless`,
    /// `funStatic`, `COMPILE` pragmas)?
    pub backends: bool,
    /// Is the polarity *inference* pass run (`Definition::polarity`)?
    pub polarity_inference: bool,

    /* -- language modes ------------------------------------------------ */
    /// Are `--without-K` / `--with-K` / `--cubical` distinct language modes,
    /// recorded in `Definition::language`?
    ///
    /// Agda: yes.  Mikan: `--cubical` is the only mode, so the field always
    /// holds the same value.
    pub language_modes: bool,
    /// Is `--cubical` on?  For Mikan always `true`; §8 risk 8 insists Cubical
    /// is not optional in either dialect's machine.
    pub cubical: bool,

    /* -- printing ------------------------------------------------------ */
    /// Print `Set`/`Setω` (Agda) or `Type`/`Typeω` (Mikan)?
    ///
    /// §7: "printer and prelude only.  `Sort' t = Univ Univ (Level' t)` is
    /// byte-identical.  Zero cost in the term representation."
    pub print_set_as_type: bool,
    /// Is `MaskP` accepted in a pattern?
    ///
    /// Mikan's termination checker only.  §7 says **do not** put `MaskP` in the
    /// shared `Pattern` enum; the termination checker gets its own pattern type
    /// or a side table, so this switch governs that pass rather than the shared
    /// datatype.
    pub mask_patterns: bool,
}

impl Default for DialectPolicy {
    fn default() -> Self {
        DialectPolicy::agda()
    }
}

impl DialectPolicy {
    /// Agda 2.9.0: everything on except the Mikan-only forks.
    #[must_use]
    pub const fn agda() -> DialectPolicy {
        DialectPolicy {
            dialect: Dialect::Agda,
            sized_types: true,
            cof_univ: false,
            lock_univ: true,
            modalities: true,
            erasure: true,
            cohesion: true,
            polarity_modality: true,
            rewriting: true,
            positivity: true,
            guardedness: true,
            backends: true,
            polarity_inference: true,
            language_modes: true,
            cubical: false,
            print_set_as_type: false,
            mask_patterns: false,
        }
    }

    /// Mikan: the deletions of §7, as policy rather than as absent fields.
    #[must_use]
    pub const fn mikan() -> DialectPolicy {
        DialectPolicy {
            dialect: Dialect::Mikan,
            sized_types: false,
            cof_univ: true,
            lock_univ: false,
            modalities: false,
            erasure: false,
            cohesion: false,
            polarity_modality: false,
            rewriting: false,
            positivity: true,
            guardedness: false,
            backends: false,
            polarity_inference: false,
            language_modes: false,
            // Mikan's only language mode.
            cubical: true,
            print_set_as_type: true,
            mask_patterns: true,
        }
    }

    /// Is this the Mikan dialect?
    #[inline]
    #[must_use]
    pub const fn is_mikan(self) -> bool {
        matches!(self.dialect, Dialect::Mikan)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_two_policies_are_distinguishable() {
        assert_eq!(DialectPolicy::default(), DialectPolicy::agda());
        assert!(!DialectPolicy::agda().is_mikan());
        assert!(DialectPolicy::mikan().is_mikan());
        assert_ne!(DialectPolicy::agda(), DialectPolicy::mikan());
    }

    /// §7's table, switch by switch, so that a change to either policy has to
    /// be deliberate.
    #[test]
    fn mikan_deletions_are_recorded_as_policy() {
        let m = DialectPolicy::mikan();
        // "rewriting, sized types, modalities, cohesion, erasure, polarity,
        // guardedness, backends: deleted wholesale".
        assert!(!m.rewriting);
        assert!(!m.sized_types);
        assert!(!m.modalities);
        assert!(!m.cohesion);
        assert!(!m.erasure);
        assert!(!m.polarity_inference);
        assert!(!m.guardedness);
        assert!(!m.backends);
        // `Sort'`: Mikan drops SizeUniv/LockUniv and adds CofUniv.
        assert!(m.cof_univ && !m.lock_univ);
        // `--cubical` is Mikan's only language mode.
        assert!(m.cubical && !m.language_modes);
        // Set/Setω renamed Type/Typeω: printer only.
        assert!(m.print_set_as_type);
    }

    /// The positivity gate is a *policy* switch, not a feature on `Occurrence`
    /// — which is shared with the termination checker — and both dialects run
    /// the checker.
    #[test]
    fn positivity_is_on_in_both_dialects() {
        assert!(DialectPolicy::agda().positivity);
        assert!(DialectPolicy::mikan().positivity);
    }

    /// A policy is `Copy` and small, so threading it through the state costs
    /// nothing and it can be read on a hot path.
    #[test]
    fn a_policy_is_cheap_to_thread() {
        assert!(std::mem::size_of::<DialectPolicy>() <= 24);
        fn takes_copy(_: DialectPolicy) {}
        let p = DialectPolicy::agda();
        takes_copy(p);
        takes_copy(p);
    }
}
