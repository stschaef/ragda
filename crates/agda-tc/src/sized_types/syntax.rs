//! `TypeChecking/SizedTypes/Syntax.hs`: size expressions and constraints.
//!
//! Generic over the rigid and flexible variables, as upstream
//! (`SizeExpr' rigid flex`).  `Offset` is an `i64`: upstream's `Offset` is
//! a newtype over `Int` and goes negative in intermediate results
//! (`Rigid i (n - m - 1)`), which `validOffset` / `truncateOffset` later
//! inspect.

use std::collections::BTreeSet;

/// `Offset`.
pub type Offset = i64;

/// `SizeExpr' rigid flex`.  The derived `Ord` follows the constructor order
/// `Const < Rigid < Infty < Flex`, as upstream's `deriving Ord`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum SizeExpr<R, F> {
    /// `Const n`.
    Const(Offset),
    /// `Rigid i n`: `i + n`.
    Rigid(R, Offset),
    /// `Infty`.
    Infty,
    /// `Flex x n`: `X + n`.
    Flex(F, Offset),
}

impl<R: Clone, F: Clone> SizeExpr<R, F> {
    /// `instance Plus (SizeExpr' r f) Offset`.
    #[must_use]
    pub fn plus(&self, m: Offset) -> Self {
        match self {
            SizeExpr::Const(n) => SizeExpr::Const(n + m),
            SizeExpr::Rigid(i, n) => SizeExpr::Rigid(i.clone(), n + m),
            SizeExpr::Flex(x, n) => SizeExpr::Flex(x.clone(), n + m),
            SizeExpr::Infty => SizeExpr::Infty,
        }
    }

    /// `offset` (a partial record selector upstream; `Infty` has none).
    #[must_use]
    pub fn offset(&self) -> Option<Offset> {
        match self {
            SizeExpr::Const(n) | SizeExpr::Rigid(_, n) | SizeExpr::Flex(_, n) => Some(*n),
            SizeExpr::Infty => None,
        }
    }

    /// `e { offset = n }`.
    #[must_use]
    pub fn with_offset(&self, n: Offset) -> Self {
        match self {
            SizeExpr::Const(_) => SizeExpr::Const(n),
            SizeExpr::Rigid(i, _) => SizeExpr::Rigid(i.clone(), n),
            SizeExpr::Flex(x, _) => SizeExpr::Flex(x.clone(), n),
            SizeExpr::Infty => SizeExpr::Infty,
        }
    }

    /// `validOffset`: offsets must be non-negative.
    #[must_use]
    pub fn valid_offset(&self) -> bool {
        match self {
            SizeExpr::Infty => true,
            _ => self.offset().is_some_and(|n| n >= 0),
        }
    }

    /// `truncateOffset`: round negative offsets up to 0.
    #[must_use]
    pub fn truncate_offset(&self) -> Self {
        match self {
            SizeExpr::Infty => SizeExpr::Infty,
            e => e.with_offset(e.offset().unwrap_or(0).max(0)),
        }
    }

    /// `fmap` over the flexible variable.
    pub fn map_flex<G>(&self, f: impl Fn(&F) -> G) -> SizeExpr<R, G> {
        match self {
            SizeExpr::Const(n) => SizeExpr::Const(*n),
            SizeExpr::Rigid(i, n) => SizeExpr::Rigid(i.clone(), *n),
            SizeExpr::Infty => SizeExpr::Infty,
            SizeExpr::Flex(x, n) => SizeExpr::Flex(f(x), *n),
        }
    }
}

/// `Cmp`: `Lt < Le`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Cmp {
    Lt,
    Le,
}

impl Cmp {
    /// `instance Dioid Cmp`: `compose = min`.
    #[must_use]
    pub fn compose(self, o: Cmp) -> Cmp {
        self.min(o)
    }
}

/// `ifLe`.
#[must_use]
pub fn if_le<A>(c: Cmp, a: A, b: A) -> A {
    match c {
        Cmp::Le => a,
        Cmp::Lt => b,
    }
}

/// `compareOffset`.
#[must_use]
pub fn compare_offset(n: Offset, c: Cmp, m: Offset) -> bool {
    match c {
        Cmp::Le => n <= m,
        Cmp::Lt => n < m,
    }
}

/// `Constraint' rigid flex`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Constraint<R, F> {
    pub left: SizeExpr<R, F>,
    pub cmp: Cmp,
    pub right: SizeExpr<R, F>,
}

impl<R: Clone, F: Clone> Constraint<R, F> {
    #[must_use]
    pub fn new(left: SizeExpr<R, F>, cmp: Cmp, right: SizeExpr<R, F>) -> Self {
        Constraint { left, cmp, right }
    }

    pub fn map_flex<G>(&self, f: impl Fn(&F) -> G) -> Constraint<R, G> {
        Constraint { left: self.left.map_flex(&f), cmp: self.cmp, right: self.right.map_flex(&f) }
    }
}

/// `Polarity`: `Least < Greatest`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Polarity {
    Least,
    Greatest,
}

/// `Solution rigid flex`.
#[derive(Clone, Debug)]
pub struct Solution<R, F: Ord> {
    pub the_solution: std::collections::BTreeMap<F, SizeExpr<R, F>>,
}

impl<R: Clone, F: Ord + Clone> Solution<R, F> {
    #[must_use]
    pub fn empty() -> Self {
        Solution { the_solution: std::collections::BTreeMap::new() }
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.the_solution.is_empty()
    }

    /// `subst sol e`.
    #[must_use]
    pub fn subst_expr(&self, e: &SizeExpr<R, F>) -> SizeExpr<R, F> {
        match e {
            SizeExpr::Flex(x, n) => match self.the_solution.get(x) {
                Some(a) => a.plus(*n),
                None => e.clone(),
            },
            _ => e.clone(),
        }
    }

    /// `subst sol c`.
    #[must_use]
    pub fn subst_constraint(&self, c: &Constraint<R, F>) -> Constraint<R, F> {
        Constraint::new(self.subst_expr(&c.left), c.cmp, self.subst_expr(&c.right))
    }

    /// `subst s (Solution m)`.
    #[must_use]
    pub fn subst_solution(&self, s: &Solution<R, F>) -> Solution<R, F> {
        Solution {
            the_solution: s
                .the_solution
                .iter()
                .map(|(k, v)| (k.clone(), self.subst_expr(v)))
                .collect(),
        }
    }
}

/// `simplify1 test c`: `None` if the constraint is contradictory.
pub fn simplify1<R, F>(
    test: &mut dyn FnMut(Constraint<R, F>) -> Option<Vec<Constraint<R, F>>>,
    c: Constraint<R, F>,
) -> Option<Vec<Constraint<R, F>>>
where
    R: Clone + PartialEq,
    F: Clone,
{
    use SizeExpr::*;
    let Constraint { left, cmp, right } = c.clone();
    match (&left, cmp, &right) {
        // rhs is Infty
        (_, Cmp::Le, Infty) => Some(vec![]),
        (Const(_), Cmp::Lt, Infty) => Some(vec![]),
        (Infty, Cmp::Lt, Infty) => None,
        (Rigid(i, _), Cmp::Lt, Infty) => test(Constraint::new(Rigid(i.clone(), 0), Cmp::Lt, Infty)),
        (Flex(..), Cmp::Lt, Infty) => {
            Some(vec![Constraint::new(left.with_offset(0), cmp, right.clone())])
        }

        // rhs is Const
        (Const(n), cmp, Const(m)) => {
            if compare_offset(*n, cmp, *m) {
                Some(vec![])
            } else {
                None
            }
        }
        (Infty, _, Const(_)) => None,
        (Rigid(i, n), cmp, Const(m)) => {
            if compare_offset(*n, cmp, *m) {
                test(Constraint::new(Rigid(i.clone(), 0), Cmp::Le, Const(m - n - if_le(cmp, 0, 1))))
            } else {
                None
            }
        }
        (Flex(x, n), cmp, Const(m)) => {
            if compare_offset(*n, cmp, *m) {
                Some(vec![Constraint::new(Flex(x.clone(), 0), Cmp::Le, Const(m - n - if_le(cmp, 0, 1)))])
            } else {
                None
            }
        }

        // rhs is Rigid
        (Infty, _, Rigid(..)) => None,
        (Const(m), cmp, Rigid(i, n)) => {
            if compare_offset(*m, cmp, *n) {
                Some(vec![])
            } else {
                test(Constraint::new(Const(m - n), cmp, Rigid(i.clone(), 0)))
            }
        }
        (Rigid(j, m), cmp, Rigid(i, n)) if i == j => {
            if compare_offset(*m, cmp, *n) {
                Some(vec![])
            } else {
                None
            }
        }
        (Rigid(..), _, Rigid(..)) => test(c),
        (Flex(x, m), cmp, Rigid(i, n)) => {
            if compare_offset(*m, cmp, *n) {
                Some(vec![Constraint::new(Flex(x.clone(), 0), Cmp::Le, Rigid(i.clone(), n - m - if_le(cmp, 0, 1)))])
            } else {
                Some(vec![Constraint::new(Flex(x.clone(), m - n + if_le(cmp, 0, 1)), Cmp::Le, Rigid(i.clone(), 0))])
            }
        }

        // rhs is Flex
        (Infty, Cmp::Le, Flex(x, _)) => Some(vec![Constraint::new(Infty, Cmp::Le, Flex(x.clone(), 0))]),
        (Infty, Cmp::Lt, Flex(..)) => None,
        (Const(m), cmp, Flex(x, n)) => {
            if compare_offset(*m, cmp, *n) {
                Some(vec![])
            } else {
                Some(vec![Constraint::new(Const(m - n + if_le(cmp, 0, 1)), Cmp::Le, Flex(x.clone(), 0))])
            }
        }
        (Rigid(i, m), cmp, Flex(x, n)) => {
            if compare_offset(*m, cmp, *n) {
                Some(vec![Constraint::new(Rigid(i.clone(), 0), cmp, Flex(x.clone(), n - m))])
            } else {
                Some(vec![Constraint::new(Rigid(i.clone(), m - n), cmp, Flex(x.clone(), 0))])
            }
        }
        (Flex(y, m), cmp, Flex(x, n)) => {
            if compare_offset(*m, cmp, *n) {
                Some(vec![Constraint::new(Flex(y.clone(), 0), cmp, Flex(x.clone(), n - m))])
            } else {
                Some(vec![Constraint::new(Flex(y.clone(), m - n), cmp, Flex(x.clone(), 0))])
            }
        }
    }
}

/// `rigids`.
pub fn rigids<R: Ord + Clone, F>(cs: &[Constraint<R, F>]) -> BTreeSet<R> {
    let mut s = BTreeSet::new();
    for c in cs {
        for e in [&c.left, &c.right] {
            if let SizeExpr::Rigid(r, _) = e {
                s.insert(r.clone());
            }
        }
    }
    s
}

/// `flexs`.
pub fn flexs<R, F: Ord + Clone>(cs: &[Constraint<R, F>]) -> BTreeSet<F> {
    let mut s = BTreeSet::new();
    for c in cs {
        for e in [&c.left, &c.right] {
            if let SizeExpr::Flex(x, _) = e {
                s.insert(x.clone());
            }
        }
    }
    s
}

/// `NamedRigid`: equality and order by the de Bruijn index only.
#[derive(Clone, Debug)]
pub struct NamedRigid {
    pub name: String,
    pub index: u32,
}

impl PartialEq for NamedRigid {
    fn eq(&self, o: &Self) -> bool {
        self.index == o.index
    }
}
impl Eq for NamedRigid {}
impl PartialOrd for NamedRigid {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for NamedRigid {
    fn cmp(&self, o: &Self) -> std::cmp::Ordering {
        self.index.cmp(&o.index)
    }
}

/// `SizeMeta`: equality and order by the meta id only.
#[derive(Clone, Debug)]
pub struct SizeMeta {
    pub id: agda_syntax::common::MetaId,
    pub args: Vec<u32>,
}

impl PartialEq for SizeMeta {
    fn eq(&self, o: &Self) -> bool {
        self.id == o.id
    }
}
impl Eq for SizeMeta {}
impl PartialOrd for SizeMeta {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for SizeMeta {
    fn cmp(&self, o: &Self) -> std::cmp::Ordering {
        self.id.cmp(&o.id)
    }
}

/// `DBSizeExpr`.
pub type DBSizeExpr = SizeExpr<NamedRigid, SizeMeta>;
/// `SizeConstraint`.
pub type SizeConstraint = Constraint<NamedRigid, SizeMeta>;

#[cfg(test)]
mod tests {
    use super::*;

    type C = Constraint<u32, u32>;

    fn id(c: C) -> Option<Vec<C>> {
        Some(vec![c])
    }

    #[test]
    fn simplify_infty_lt_infty_is_contradictory() {
        let c: C = Constraint::new(SizeExpr::Infty, Cmp::Lt, SizeExpr::Infty);
        assert!(simplify1(&mut id, c).is_none());
    }

    #[test]
    fn simplify_flex_rigid_shifts_offsets() {
        // X + 2 <= i + 1   ~>   X + 1 <= i
        let c: C = Constraint::new(SizeExpr::Flex(7, 2), Cmp::Le, SizeExpr::Rigid(0, 1));
        let r = simplify1(&mut id, c).unwrap();
        assert_eq!(r, vec![Constraint::new(SizeExpr::Flex(7, 1), Cmp::Le, SizeExpr::Rigid(0, 0))]);
        // X < i   ~>   X + 1 <= i
        let c: C = Constraint::new(SizeExpr::Flex(7, 0), Cmp::Lt, SizeExpr::Rigid(0, 0));
        let r = simplify1(&mut id, c).unwrap();
        assert_eq!(r, vec![Constraint::new(SizeExpr::Flex(7, 1), Cmp::Le, SizeExpr::Rigid(0, 0))]);
    }

    #[test]
    fn simplify_rigid_self() {
        let c: C = Constraint::new(SizeExpr::Rigid(3, 1), Cmp::Le, SizeExpr::Rigid(3, 0));
        assert!(simplify1(&mut id, c).is_none());
        let c: C = Constraint::new(SizeExpr::Rigid(3, 0), Cmp::Lt, SizeExpr::Rigid(3, 1));
        assert_eq!(simplify1(&mut id, c), Some(vec![]));
    }
}
