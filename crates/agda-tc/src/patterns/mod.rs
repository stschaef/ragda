//! `Agda.TypeChecking.Patterns.*`.
//!
//! [`r#match`] is `Agda.TypeChecking.Patterns.Match`: matching a clause's
//! `DeBruijnPattern`s against a spine of eliminations, reducing the arguments
//! as it goes.
//!
//! It is deliberately *not* on the evaluator's hot path — that goes through
//! the case tree (`docs/TYPECHECKER-DESIGN.md` §4.3, and
//! [`crate::compiled_clause::compile_clauses`] is what builds it).  But the
//! clause compiler needs the same notion of "does this pattern match this
//! argument" to decide where to split, the rewriter matches rule left-hand
//! sides with it, and a definition whose clauses have not been compiled has
//! nothing else.  There is exactly one implementation and all three use it.

pub mod r#match;

pub use r#match::{match_patterns, Match, Simplification};
