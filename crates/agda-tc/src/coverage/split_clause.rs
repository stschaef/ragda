//! `Agda.TypeChecking.Coverage.SplitClause`: the state a coverage check
//! carries down one branch of the split tree, and what one split produces.
//!
//! # Deviation from the Haskell original
//!
//! * `scCheckpoints` is dropped.  It exists upstream so that
//!   `inferMissingClause` can elaborate an inferred instance clause in the
//!   right module-parameter scope; `inferMissingClause` is not ported (see
//!   `coverage/mod.rs`), and `Rules/LHS` refuses a non-empty ambient context
//!   anyway, so the map would be empty in every reachable state.  Carrying an
//!   always-empty map would be a lie about what has been checked.
//! * `IInfo`/`UnifyEquiv` are dropped.  They carry the left inverse the
//!   cubical `transpX` clause generator needs, and `Rules/LHS/Unify` does not
//!   compute a left inverse at all (`Unify/LeftInverse.hs` is not ported).
//!   A `NoInfo` field that is always `NoInfo` would be the same lie.

use agda_syntax::common::NamedArg;

use crate::syntax_internal::{DomId, Telescope};

use super::split_pattern::{SplitPatSubst, SplitPattern};
use super::split_tree::SplitTag;

/// `SplitClause`.
#[derive(Clone, Debug)]
pub struct SplitClause {
    /// `scTel`: the types of the variables in [`Self::pats`].
    pub tel: Telescope,
    /// `scPats`: the patterns leading to the branch under consideration.
    pub pats: Vec<NamedArg<SplitPattern>>,
    /// `scSubst`: `scTel ⊢ subst : (the context before the last split)`.
    ///
    /// Deliberately **not** transitive: it is recomputed by each
    /// [`compute_neighbourhood`](super::split::compute_neighbourhood) and
    /// reset to the identity by anything that does not split on a variable.
    /// Agda issue #1294 is what happens when it is applied to the target type
    /// twice.
    pub subst: SplitPatSubst,
    /// `scTarget`: the type of the right-hand side, in [`Self::tel`].
    pub target: Option<DomId>,
}

impl SplitClause {
    /// `clauseToSplitClause`.
    #[must_use]
    pub fn of_clause(cl: &crate::syntax_internal::Clause, target: Option<DomId>) -> SplitClause {
        SplitClause {
            tel: cl.tel.clone(),
            pats: super::split_pattern::to_split_patterns(&cl.named_pats),
            subst: SplitPatSubst::id(),
            target,
        }
    }
}

/// `Covering`: what splitting one variable of a [`SplitClause`] produces.
#[derive(Clone, Debug)]
pub struct Covering {
    /// `covSplitArg`.
    pub split_arg: super::split_tree::SplitArg,
    /// `covSplitClauses`: one clause per constructor or literal.
    ///
    /// **Empty means the split variable's type has no inhabitants**, not
    /// "nothing to do": see [`super::cover`], which is the only place allowed
    /// to read it that way, and the note there.
    pub clauses: Vec<(SplitTag, SplitClause)>,
    /// The constructors whose split carries `TheInfo UnifyEquiv`
    /// (`IInfo`, `Coverage.hs:1066`), for `createMissingIndexedClauses`.
    pub infos: Vec<(crate::syntax_internal::QNameId, super::indexed::UnifyEquiv)>,
    /// Whether upstream's `createMissingHCompClause` could build the
    /// `hcomp` branch's clause is checked by `cover`, after
    /// `createMissingIndexedClauses` (`super::split::HCompObligation`).
    pub hcomp_obligation: Option<super::split::HCompObligation>,
}

impl Covering {
    /// `splitClauses`.
    #[must_use]
    pub fn split_clauses(&self) -> Vec<&SplitClause> {
        self.clauses.iter().map(|(_, c)| c).collect()
    }
}
