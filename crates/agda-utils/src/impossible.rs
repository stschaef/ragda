//! Mirrors `Agda.Utils.Impossible`.
//!
//! Upstream reports an internal error by throwing an `Impossible` exception
//! carrying a `CallStack`, whose `Show` instance renders the two-line message
//! that shows up verbatim in bug reports and in a number of golden test
//! outputs:
//!
//! ```text
//! An internal error has occurred. Please report this as a bug.
//! Location of the error: <call site>
//! ```
//!
//! and, for `__UNREACHABLE__`:
//!
//! ```text
//! We reached a program point we did not want to reach.
//! Location of the error: <call site>
//! ```
//!
//! # Deviation from the Haskell original
//!
//! Upstream's `HasCallStack` machinery captures a full chain of call sites
//! (function name, file, line and column, one per `__IMPOSSIBLE__`-adjacent
//! call up the stack) and `prettyCallStack` renders them one per line. Rust
//! has no equivalent of `HasCallStack` that composes across ordinary function
//! calls; the closest built-ins are the `file!()`/`line!()`/`column!()`
//! macros, which only see the *immediate* call site. We therefore report a
//! single `file:line:column` location rather than a chain — this is exactly
//! what upstream shows in the overwhelmingly common case (a single
//! `__IMPOSSIBLE__` with no caller propagation via `__IMPOSSIBLE__1`), so the
//! fixed message text that tests check against is unaffected. The `Impossible`
//! sum type itself (three variants, an `Eq`/`Ord` instance that treats all
//! values as equal, `CatchImpossible`) is not ported: Rust's panic/unwind
//! story does not give us a typed exception to pattern-match on the way GHC's
//! `Control.Exception` does, and nothing in the codebase we are porting to
//! catches `Impossible` selectively (`agda -O0` aside). If a caller needs to
//! catch one of these panics, `std::panic::catch_unwind` on a payload that is
//! `downcast`-able to `&str`/`String` is the Rust equivalent; see the tests
//! below for the pattern.
//!
//! `ImpMissingDefinitions` (raised when a required `BUILTIN` is unbound) is
//! not ported: it belongs with the builtin-binding infrastructure, which does
//! not exist in this crate yet. Revisit when `Agda.TypeChecking.Monad.Builtin`
//! is ported.

/// The fixed header upstream's `Show Impossible` prints for `Impossible`.
///
/// Exposed so callers that need to match on the panic payload (typically in
/// tests) don't have to restate the string.
pub const IMPOSSIBLE_HEADER: &str =
    "An internal error has occurred. Please report this as a bug.";

/// The fixed header upstream's `Show Impossible` prints for `Unreachable`.
pub const UNREACHABLE_HEADER: &str = "We reached a program point we did not want to reach.";

/// Abort with upstream's `__IMPOSSIBLE__` message, reporting the call site.
///
/// Use this at a program point that upstream's authors believed could never
/// be reached given the invariants maintained elsewhere in the type checker.
/// Being wrong about that is a bug, not a recoverable error, so this panics
/// rather than returning a `Result`.
#[macro_export]
macro_rules! impossible {
    () => {
        panic!(
            "{}\nLocation of the error: {}:{}:{}",
            $crate::impossible::IMPOSSIBLE_HEADER,
            file!(),
            line!(),
            column!(),
        )
    };
}

/// `impossible!()` guarded by a condition: aborts iff `cond` holds.
///
/// Mirrors the common upstream idiom `when cond __IMPOSSIBLE__`.
#[macro_export]
macro_rules! impossible_if {
    ($cond:expr) => {
        if $cond {
            $crate::impossible!();
        }
    };
}

/// Abort with upstream's `__UNREACHABLE__` message, reporting the call site.
///
/// Use this instead of [`impossible!`] at a program point that is reachable
/// in principle (so calling it "impossible" would be misleading) but is known
/// not to be reached for the run at hand.
#[macro_export]
macro_rules! unreachable_here {
    () => {
        panic!(
            "{}\nLocation of the error: {}:{}:{}",
            $crate::impossible::UNREACHABLE_HEADER,
            file!(),
            line!(),
            column!(),
        )
    };
}

/// `unreachable_here!()` guarded by a condition: aborts iff `cond` holds.
#[macro_export]
macro_rules! unreachable_when {
    ($cond:expr) => {
        if $cond {
            $crate::unreachable_here!();
        }
    };
}

#[cfg(test)]
mod tests {
    use std::panic::{self, AssertUnwindSafe};

    fn panic_message(f: impl FnOnce()) -> String {
        let prev = panic::take_hook();
        panic::set_hook(Box::new(|_| {})); // silence the default backtrace print
        let result = panic::catch_unwind(AssertUnwindSafe(f));
        panic::set_hook(prev);
        match result {
            Ok(()) => panic!("expected a panic, got none"),
            Err(payload) => payload
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
                .expect("panic payload was not a string"),
        }
    }

    #[test]
    fn impossible_reports_the_standard_header() {
        let msg = panic_message(|| impossible!());
        assert!(msg.starts_with(super::IMPOSSIBLE_HEADER), "{msg}");
        assert!(msg.contains("Location of the error:"), "{msg}");
        assert!(msg.contains(file!()), "{msg}");
    }

    #[test]
    fn unreachable_here_reports_the_standard_header() {
        let msg = panic_message(|| unreachable_here!());
        assert!(msg.starts_with(super::UNREACHABLE_HEADER), "{msg}");
    }

    #[test]
    fn impossible_if_only_panics_when_true() {
        // Should not panic.
        impossible_if!(false);

        let msg = panic_message(|| impossible_if!(true));
        assert!(msg.starts_with(super::IMPOSSIBLE_HEADER), "{msg}");
    }

    #[test]
    fn unreachable_when_only_panics_when_true() {
        unreachable_when!(1 + 1 == 3);

        let msg = panic_message(|| unreachable_when!(1 + 1 == 2));
        assert!(msg.starts_with(super::UNREACHABLE_HEADER), "{msg}");
    }
}
