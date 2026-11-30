//! `Agda.Syntax.Reflected`: the reflected syntax a `TC` computation hands
//! back, decoded out of internal terms by `reflection::unquote`.
//!
//! The trees are user-sized, so every decoder that builds one carries the
//! depth budget of [`super::depth_check`]; at that depth the derived `Drop`s
//! below are within the stack.

use crate::syntax_internal::QNameId;
use agda_syntax::common::{ArgInfo, MetaId};
use agda_syntax::literal::Literal;

/// `Arg a`, with upstream's `ArgInfo` (`Reflected` origin).
#[derive(Clone, Debug)]
pub struct RArg<T> {
    pub info: ArgInfo,
    pub x: T,
}

/// `Abs a`: `Abs String a`.
#[derive(Clone, Debug)]
pub struct RAbs<T> {
    pub name: String,
    pub body: T,
}

/// `R.Elim = Apply (Arg Term)`; post-fix projections are not part of the
/// reflected syntax.
pub type RElims = Vec<RArg<RTerm>>;

/// `R.Term`.
#[derive(Clone, Debug)]
pub enum RTerm {
    Var(u32, RElims),
    Con(QNameId, RElims),
    Def(QNameId, RElims),
    Meta(MetaId, RElims),
    Lam(agda_syntax::common::Hiding, Box<RAbs<RTerm>>),
    ExtLam(Vec<RClause>, RElims),
    Pi(Box<RArg<RTerm>>, Box<RAbs<RTerm>>),
    Sort(Box<RSort>),
    Lit(Literal),
    Unknown,
}

/// `R.Sort`.
#[derive(Clone, Debug)]
pub enum RSort {
    SetS(RTerm),
    LitS(u64),
    PropS(RTerm),
    PropLitS(u64),
    InfS(u64),
    UnknownS,
}

/// `R.Pattern`.
#[derive(Clone, Debug)]
pub enum RPattern {
    ConP(QNameId, Vec<RArg<RPattern>>),
    DotP(RTerm),
    VarP(u32),
    LitP(Literal),
    ProjP(QNameId),
    AbsurdP(u32),
}

/// `R.Clause`: the telescope is `[(Text, Arg Type)]`, outermost first.
#[derive(Clone, Debug)]
pub enum RClause {
    Clause(Vec<(String, RArg<RTerm>)>, Vec<RArg<RPattern>>, RTerm),
    AbsurdClause(Vec<(String, RArg<RTerm>)>, Vec<RArg<RPattern>>),
}
