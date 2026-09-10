//! Mirrors `Agda.Interaction.ExitCode`, extended with the codes this port
//! needs and Agda does not have.
//!
//! # Deviation from the Haskell original
//!
//! The Haskell `AgdaError` is ported verbatim, spelling and all, so that a
//! reader can diff the two.  What is added is [`RagdaError`]: two exit codes
//! that describe situations Agda cannot be in, namely "this part of the port
//! does not exist yet" and "the memory budget was exceeded".  They are
//! deliberately chosen outside the set Agda ever returns
//! (`{0, 1, 42, 71, 113, 120}`, checked against `agda` 2.9.0), so the
//! conformance harness can tell "we have not got there yet" apart from "we got
//! there and were wrong" purely from the exit status.
//!
//! # The contract, in one table
//!
//! | Code | Meaning                                        | Origin |
//! |------|------------------------------------------------|--------|
//! | 0    | success                                        | Agda   |
//! | 1    | unknown error (uncaught exception)             | Agda   |
//! | 42   | type-checking error, including parse errors    | Agda   |
//! | 71   | command-line option error                      | Agda   |
//! | 113  | interaction command error                      | Agda   |
//! | 120  | internal error (`__IMPOSSIBLE__`)              | Agda   |
//! | 86   | **a pipeline stage is not implemented yet**    | ragda  |
//! | 87   | **the `--max-heap-mb` budget was exceeded**    | ragda  |
//!
//! 86 is the mnemonic: in kitchen slang, to *eighty-six* something is to
//! strike it off the menu.

/// `AgdaError`.  The exit codes Agda itself uses.
///
/// Ported whole rather than trimmed to what the driver returns today: the
/// point of this enum is to be the record of Agda's contract, and a harness
/// reading it should see all of it.
// The `...Error` suffix on every variant is Haskell's spelling, kept so the
// two trees diff (PORTING.md, "Naming").
#[allow(clippy::enum_variant_names)]
#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AgdaError {
    UnknownError,
    TCMError,
    OptionError,
    CommandError,
    ImpossibleError,
}

impl AgdaError {
    /// `agdaErrorToInt`.
    pub fn to_int(self) -> i32 {
        match self {
            AgdaError::UnknownError => 1,
            AgdaError::TCMError => 42,
            AgdaError::OptionError => 71,
            AgdaError::CommandError => 113,
            AgdaError::ImpossibleError => 120,
        }
    }

    /// `agdaErrorFromInt`.
    #[allow(dead_code)] // Used by the tests, and by any harness linking this.
    pub fn from_int(n: i32) -> Option<AgdaError> {
        [
            AgdaError::UnknownError,
            AgdaError::TCMError,
            AgdaError::OptionError,
            AgdaError::CommandError,
            AgdaError::ImpossibleError,
        ]
        .into_iter()
        .find(|e| e.to_int() == n)
    }
}

/// Exit codes with no Haskell counterpart.  See the module documentation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RagdaError {
    /// A pipeline stage the port has not reached yet.  Always accompanied by
    /// a line on stderr of the form `ragda: unimplemented: <stage>: <detail>`.
    Unimplemented,
    /// The `--max-heap-mb` budget was exceeded.  Always accompanied by a line
    /// on stderr of the form `ragda: memory budget exceeded: ...`.
    MemoryBudget,
}

impl RagdaError {
    pub fn to_int(self) -> i32 {
        match self {
            RagdaError::Unimplemented => 86,
            RagdaError::MemoryBudget => 87,
        }
    }
}

/// The code returned when everything worked.  `exitSuccess`.
pub const SUCCESS: i32 = 0;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trips() {
        for e in [
            AgdaError::UnknownError,
            AgdaError::TCMError,
            AgdaError::OptionError,
            AgdaError::CommandError,
            AgdaError::ImpossibleError,
        ] {
            assert_eq!(AgdaError::from_int(e.to_int()), Some(e));
        }
    }

    /// The whole point of our codes: they must not collide with Agda's, or the
    /// harness cannot distinguish "not ported" from "ported and wrong".
    #[test]
    fn ragda_codes_are_disjoint_from_agdas() {
        for r in [RagdaError::Unimplemented, RagdaError::MemoryBudget] {
            assert_eq!(AgdaError::from_int(r.to_int()), None);
            assert_ne!(r.to_int(), SUCCESS);
        }
        assert_ne!(
            RagdaError::Unimplemented.to_int(),
            RagdaError::MemoryBudget.to_int()
        );
    }

    /// Codes above 125 are claimed by POSIX shells (126 "not executable",
    /// 127 "not found", 128+n "killed by signal n").
    #[test]
    fn ragda_codes_avoid_the_shell_reserved_range() {
        for r in [RagdaError::Unimplemented, RagdaError::MemoryBudget] {
            assert!((2..=125).contains(&r.to_int()));
        }
    }
}
