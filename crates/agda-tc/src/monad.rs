//! `Agda.TypeChecking.Monad.*`: the state, the environment, the error type,
//! the undo journal, and the context.
//!
//! `docs/TYPECHECKER-DESIGN.md` §2 and §3.  Start at [`base`], which defines
//! the interface every other module in the crate is written against.
//!
//! # Map to the Haskell
//!
//! | upstream | here |
//! |---|---|
//! | `Monad/Base.hs` (types) | [`base`] — `TCEnv`, `TCErr`, `TypeError`, `Closure`, `MetaVariable`, `Judgement` |
//! | `Monad/Base.hs` (state) | [`state`] — `TCState`, the undo journal, the meta store, the constraint queue, the signature |
//! | `Monad/Context.hs` | [`context`] — the context stack and `CheckpointId` |
//! | `Monad/Builtin.hs` | [`builtin`] — the `{-# BUILTIN #-}` table, `HasBuiltins`, and the registries it derives |
//! | `Monad/{Signature,MetaVars,Constraints,State}.hs` | the journaled accessors in [`state`] |
//! | the ~40 mtl classes | nothing; they are plain functions (§2.1) |
//!
//! # The front end runs in `TCM` too, and §5 does not say so
//!
//! `Agda.Syntax.Scope.Monad` (1168 lines) and
//! `Agda.Syntax.Translation.ConcreteToAbstract` (4219 lines) are both
//! unported and both blocked on this interface.  **`ConcreteToAbstract` does
//! not appear in TYPECHECKER-DESIGN §5's wave plan at all**, and there is no
//! `Translation/` directory in the repo, so nothing in the design document
//! constrains it — yet 5387 lines of front end will be written against
//! [`base::Tc`].
//!
//! The consequence for this interface is that `TCM` must be usable by a caller
//! that has **no signature and no metavariables**.  It is, deliberately; see
//! the note on [`base::Tc`] and the `a_scope_checker_can_use_the_monad` test,
//! which pins the three properties that make it so.  The intended entry point
//! is
//!
//! ```text
//! scope_check_module(tc: &mut Tc<'_>, m: &concrete::Module)
//!     -> TCM<abstract_syntax::Module>
//! ```
//!
//! # What is deliberately not here yet
//!
//! `Monad/{Debug,Options,Statistics,Trace,Caching,Benchmark}.hs`.
//! §2.3 puts statistics and benchmarking "behind a compile-time feature *and*
//! a runtime flag, default off" (item 7 on the §1.8 retention list is that
//! they grow monotonically upstream), and options belong with the driver.
//! Neither constrains the interface this wave freezes.
//!
//! `Monad/Builtin.hs` **was** on that list and is now [`builtin`].  It turned
//! out to constrain rather more than the interface: four landed passes
//! (`reduce`'s literal/constructor duality for naturals, `conversion::atom`'s
//! `constructorForm`, `conversion::cubical`'s entire interval lattice, and
//! `conversion::levels`' `levelType'`) were implemented, tested, and **inert**
//! for want of a table to ask which `QName` is `suc`.

pub mod base;
pub mod builtin;
pub mod context;
pub mod signature;
pub mod state;

pub use base::{
    catch_pattern_err, impossible, pattern_violation, try_speculative,
    try_speculative_keeping_warnings, Call, Comparison, Closure, TCEnv, TCErr, Tc, TypeError, TCM,
};
pub use context::{CheckpointId, Context, ContextId, CxEntry};
pub use state::{TCState, Undo, UndoMark};
