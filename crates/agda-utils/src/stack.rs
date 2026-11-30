//! Grow the stack on demand: `rustc_data_structures::stack`.
//!
//! GHC grows a Haskell thread's stack on demand, so upstream recurses on
//! user-sized structure (nesting of terms, patterns, case trees, modules)
//! with no limit and no stack overflow.  This port recurses the same way and
//! gets the same property the way rustc does: every recursive entry point
//! runs its body through [`ensure_sufficient_stack`], which, when less than
//! [`RED_ZONE`] of the current stack segment is left, continues on a fresh
//! heap-allocated segment of [`STACK_PER_RECURSION`] bytes (`stacker`).  The
//! depth of a recursion is then bounded by memory, as upstream's is, and not
//! by a frame count.
//!
//! The `unsafe` this needs lives in `stacker`/`psm`, as it does for rustc;
//! this crate stays `#![forbid(unsafe_code)]`.

/// Grow when less than this much of the current segment is left.  rustc's
/// value: enough for the largest frame between two calls of
/// [`ensure_sufficient_stack`].
pub const RED_ZONE: usize = 100 * 1024;

/// The size of each new segment.  rustc's value.
pub const STACK_PER_RECURSION: usize = 1024 * 1024;

/// Run `f`, first moving to a new stack segment if the current one is
/// nearly exhausted.  Cheap when it is not: one comparison against the
/// thread's recorded stack limit.
#[inline]
pub fn ensure_sufficient_stack<R>(f: impl FnOnce() -> R) -> R {
    stacker::maybe_grow(RED_ZONE, STACK_PER_RECURSION, f)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A recursion far deeper than the 2 MiB test-thread stack allows.
    #[test]
    fn deep_recursion_grows_the_stack() {
        fn go(n: u32) -> u32 {
            let pad = std::hint::black_box([0u8; 512]);
            if n == 0 {
                return u32::from(pad[0]);
            }
            ensure_sufficient_stack(|| go(n - 1)) + 1
        }
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| assert_eq!(go(200_000), 200_000))
            .unwrap()
            .join()
            .unwrap();
    }
}
