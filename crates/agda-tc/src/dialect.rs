//! The subsystem policy: named switches for the checker's detachable
//! subsystems.
//!
//! # Why this exists rather than `#[cfg]`
//!
//! The porting rules settle this, and the rule is hard:
//!
//! > **Cargo features only for the 63 genuinely detachable modules** (sized
//! > types, rewriting, backends, musical coinduction).  Hard rule: a feature
//! > may gate a `pub mod` and a call site, **never a field inside a `struct`
//! > or `enum`**.
//!
//! and it explicitly rejects the alternatives:
//!
//! > Rejected, with reasons: compile-time-only features (kills the single
//! > binary and the language server, and puts `#[cfg]` inside core enums) and
//! > generic parameterisation `Term<D>` (infects all 150k lines).
//!
//! So every field of the core datatypes is present in every build, and
//! whether a subsystem runs is one of the named switches below — "greppable
//! and testable", built once and threaded through
//! [`crate::monad::state::TCState`].  Where a switch is off, the field it
//! governs stays and the switch says whether anything may write to it.
//!
//! # What a Cargo feature may still gate
//!
//! Whole modules, once they exist: `TypeChecking::Rewriting::*`,
//! `TypeChecking::SizedTypes::*`, `Compiler::*`, `Rules::Positivity`.  None of
//! them do yet, which is why `agda-tc` declares exactly one feature
//! (`arena-paranoia`) and no subsystem features at all.  Add the feature when
//! the module lands, not before, and gate the `pub mod` and its call sites —
//! never a field.

/// The named subsystem switches.
///
/// Built once by [`DialectPolicy::agda`] and then read, never mutated: the
/// checker must not change policy mid-run.
///
/// A call site reads the switch whose name says what the subsystem is, so
/// `grep` finds every place a given subsystem is observed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DialectPolicy {
    /* -- sorts --------------------------------------------------------- */
    /// Is `SizeUniv` inhabited and are sized types checked?
    ///
    /// With this off nothing constructs a `Sort::SizeUniv` and `SIZEUNIV` is
    /// not a builtin; the variant is present either way.
    pub sized_types: bool,
    /// Is `LockUniv` inhabited?
    pub lock_univ: bool,

    /* -- modalities ---------------------------------------------------- */
    /// Are non-default modalities accepted?
    ///
    /// With this off the five `ArgInfo` fields are all still there (rule 1)
    /// but only ever hold their defaults.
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
    /// `matchable` is a set per definition and is the thing that is worth
    /// dropping when rewriting is off, so the *policy* is what keeps it empty,
    /// not the absence of the field.
    pub rewriting: bool,
    /// Is the positivity checker run, and is `Definition::arg_occurrences`
    /// populated?
    ///
    /// The gate belongs here rather than on `Occurrence` or on that field:
    /// the type is shared with the termination checker and the field is
    /// present in every build.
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
    pub language_modes: bool,
}

impl Default for DialectPolicy {
    fn default() -> Self {
        DialectPolicy::agda()
    }
}

impl DialectPolicy {
    /// Agda 2.9.0: every subsystem on.
    #[must_use]
    pub const fn agda() -> DialectPolicy {
        DialectPolicy {
            sized_types: true,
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
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_default_policy_is_agda() {
        assert_eq!(DialectPolicy::default(), DialectPolicy::agda());
    }

    /// The positivity gate is a *policy* switch, not a feature on `Occurrence`
    /// — which is shared with the termination checker.
    #[test]
    fn positivity_is_on() {
        assert!(DialectPolicy::agda().positivity);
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
