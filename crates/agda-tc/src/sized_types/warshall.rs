//! `TypeChecking/SizedTypes/WarshallSolver.hs`: the size constraint solver
//! proper, over a graph of size variables.
//!
//! Only the part `Solve.hs` reaches is ported: `hypGraph`,
//! `constraintGraph`, `solveGraph` and `iterateSolver` with their helpers.
//! The forest variants (`constraintGraphs`, `solveGraphs`,
//! `infinityFlexs`) have no caller upstream either.
//!
//! The graph is upstream's `Agda.Utils.Graph.AdjacencyMap.Unidirectional`:
//! an ordered map from source to an ordered map from target to label, in
//! which every target is also a key (`insertWith`'s `insNode`).  Ordered maps
//! keep the traversal orders upstream's results can depend on (the fold in
//! `transClos`, `Set.toList` of bounds).
//!
//! Errors are upstream's `Error = TCM Doc`, rendered to a string at once.

use super::syntax::{simplify1, Cmp, Constraint, Offset, Solution, SizeExpr};
use std::collections::{BTreeMap, BTreeSet};

/// `Weight`.  `Offset < Infinity`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Weight {
    Offset(Offset),
    Infinity,
}

impl Weight {
    fn negative(self) -> bool {
        matches!(self, Weight::Offset(x) if x < 0)
    }

    /// `plus e w` for `e : Offset` (`instance Plus Offset Weight Weight`).
    fn plus_offset(self, e: Offset) -> Weight {
        match self {
            Weight::Infinity => Weight::Infinity,
            Weight::Offset(x) => Weight::Offset(e + x),
        }
    }
}

/// `Label`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Label {
    Label(Cmp, Offset),
    /// `LInf`: nodes not connected.
    LInf,
}

impl Label {
    /// `toWeight`.
    #[must_use]
    pub fn to_weight(self) -> Weight {
        match self {
            Label::Label(Cmp::Le, w) => Weight::Offset(w),
            Label::Label(Cmp::Lt, w) => Weight::Offset(w - 1),
            Label::LInf => Weight::Infinity,
        }
    }

    fn negative(self) -> bool {
        self.to_weight().negative()
    }

    /// `instance Ord Label`'s `<=`.
    #[must_use]
    pub fn le(self, o: Label) -> bool {
        match (self, o) {
            (Label::Label(Cmp::Lt, w), Label::Label(Cmp::Lt, w2)) => w <= w2,
            (Label::Label(Cmp::Le, w), Label::Label(Cmp::Le, w2)) => w <= w2,
            (Label::Label(Cmp::Lt, w), Label::Label(Cmp::Le, w2)) => w - 1 <= w2,
            (Label::Label(Cmp::Le, w), Label::Label(Cmp::Lt, w2)) => w + 1 <= w2,
            (_, Label::LInf) => true,
            (Label::LInf, Label::Label(..)) => false,
        }
    }

    /// `meet`.
    #[must_use]
    pub fn meet(self, o: Label) -> Label {
        match (self, o) {
            (Label::LInf, l) | (l, Label::LInf) => l,
            (Label::Label(Cmp::Lt, w), Label::Label(Cmp::Lt, w2)) => Label::Label(Cmp::Lt, w.min(w2)),
            (Label::Label(Cmp::Le, w), Label::Label(Cmp::Le, w2)) => Label::Label(Cmp::Le, w.min(w2)),
            (Label::Label(Cmp::Lt, w), Label::Label(Cmp::Le, w2)) => Label::Label(Cmp::Lt, w.min(w2 + 1)),
            (Label::Label(Cmp::Le, w), Label::Label(Cmp::Lt, w2)) => Label::Label(Cmp::Lt, (w + 1).min(w2)),
        }
    }

    /// `compose` (`instance Dioid Label`).
    #[must_use]
    pub fn compose(self, o: Label) -> Label {
        match (self, o) {
            (Label::Label(Cmp::Lt, w), Label::Label(Cmp::Lt, w2)) => Label::Label(Cmp::Lt, w + w2 - 1),
            (Label::Label(c, w), Label::Label(c2, w2)) => Label::Label(c.compose(c2), w + w2),
            _ => Label::LInf,
        }
    }

    /// `unitCompose`.
    pub const UNIT: Label = Label::Label(Cmp::Le, 0);

    fn is_top(self) -> bool {
        matches!(self, Label::LInf)
    }
}

/// `Node rigid flex`, ordered `NodeZero < NodeInfty < NodeRigid < NodeFlex`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Node<R, F> {
    NodeZero,
    NodeInfty,
    NodeRigid(R),
    NodeFlex(F),
}

impl<R: Clone, F: Clone> Node<R, F> {
    /// `nodeToSizeExpr`.
    fn to_size_expr(&self) -> SizeExpr<R, F> {
        match self {
            Node::NodeZero => SizeExpr::Const(0),
            Node::NodeInfty => SizeExpr::Infty,
            Node::NodeRigid(i) => SizeExpr::Rigid(i.clone(), 0),
            Node::NodeFlex(x) => SizeExpr::Flex(x.clone(), 0),
        }
    }
}

/// `nodeFromSizeExpr`.
fn node_from_size_expr<R: Clone, F: Clone>(e: &SizeExpr<R, F>) -> (Node<R, F>, Offset) {
    match e {
        SizeExpr::Const(n) => (Node::NodeZero, *n),
        SizeExpr::Rigid(i, n) => (Node::NodeRigid(i.clone()), *n),
        SizeExpr::Flex(x, n) => (Node::NodeFlex(x.clone()), *n),
        SizeExpr::Infty => (Node::NodeInfty, 0),
    }
}

/// `plus e w` for `e : SizeExpr` (`instance Plus (SizeExpr' r f) Weight`).
fn expr_plus_weight<R: Clone, F: Clone>(e: &SizeExpr<R, F>, w: Weight) -> SizeExpr<R, F> {
    match w {
        Weight::Infinity => SizeExpr::Infty,
        Weight::Offset(x) => e.plus(x),
    }
}

/// An edge.
#[derive(Clone, Debug)]
pub struct Edge<R, F> {
    pub src: Node<R, F>,
    pub dest: Node<R, F>,
    pub label: Label,
}

/// `edgeFromConstraint`.
fn edge_from_constraint<R: Clone, F: Clone>(c: &Constraint<R, F>) -> Edge<R, F> {
    let (l, n) = node_from_size_expr(&c.left);
    let (r, m) = node_from_size_expr(&c.right);
    Edge { src: l, dest: r, label: Label::Label(c.cmp, m - n) }
}

/// The unidirectional adjacency map.
#[derive(Clone, Debug)]
pub struct Graph<R: Ord, F: Ord> {
    g: BTreeMap<Node<R, F>, BTreeMap<Node<R, F>, Label>>,
}

impl<R: Ord + Clone, F: Ord + Clone> Graph<R, F> {
    #[must_use]
    pub fn empty() -> Self {
        Graph { g: BTreeMap::new() }
    }

    /// `insertEdge e g`: drop a top label, else `insertEdgeWith meet`.
    pub fn insert_edge(&mut self, e: Edge<R, F>) {
        if e.label.is_top() {
            return;
        }
        let m = self.g.entry(e.src).or_default();
        match m.get_mut(&e.dest) {
            Some(old) => *old = e.label.meet(*old),
            None => {
                m.insert(e.dest.clone(), e.label);
            }
        }
        self.g.entry(e.dest).or_default();
    }

    /// `lookupEdge g s t`.
    #[must_use]
    pub fn lookup(&self, s: &Node<R, F>, t: &Node<R, F>) -> Option<Label> {
        self.g.get(s)?.get(t).copied()
    }

    /// `graphToList`: by source, then target.
    #[must_use]
    pub fn edges(&self) -> Vec<Edge<R, F>> {
        let mut out = Vec::new();
        for (s, m) in &self.g {
            for (t, l) in m {
                out.push(Edge { src: s.clone(), dest: t.clone(), label: *l });
            }
        }
        out
    }

    /// `nodes`.
    pub fn nodes(&self) -> impl Iterator<Item = &Node<R, F>> {
        self.g.keys()
    }

    /// `outgoing g s`.
    fn outgoing(&self, s: &Node<R, F>) -> Vec<Edge<R, F>> {
        match self.g.get(s) {
            Some(m) => m
                .iter()
                .map(|(t, l)| Edge { src: s.clone(), dest: t.clone(), label: *l })
                .collect(),
            None => Vec::new(),
        }
    }

    /// `incoming g t`.
    fn incoming(&self, t: &Node<R, F>) -> Vec<Edge<R, F>> {
        let mut out = Vec::new();
        for (s, m) in &self.g {
            if let Some(l) = m.get(t) {
                out.push(Edge { src: s.clone(), dest: t.clone(), label: *l });
            }
        }
        out
    }

    /// `negative g = any negative . diagonal`.
    fn negative(&self) -> bool {
        self.g.iter().any(|(s, m)| m.get(s).is_some_and(|l| l.negative()))
    }
}

/// `transClos`: Floyd-Warshall.  `srcs` and `dests` are those of the input
/// graph, and each step reads the graph as it was before that step.
fn trans_clos<R: Ord + Clone, F: Ord + Clone>(mut g: Graph<R, F>) -> Graph<R, F> {
    let all: Vec<Node<R, F>> = g.g.keys().cloned().collect();
    let srcs: Vec<Node<R, F>> = g.g.iter().filter(|(_, m)| !m.is_empty()).map(|(s, _)| s.clone()).collect();
    let dests: Vec<Node<R, F>> = {
        let mut s: BTreeSet<Node<R, F>> = BTreeSet::new();
        for m in g.g.values() {
            s.extend(m.keys().cloned());
        }
        s.into_iter().collect()
    };
    for v in &all {
        let mut new = Vec::new();
        for u in &srcs {
            let Some(l1) = g.lookup(u, v) else { continue };
            for w in &dests {
                if let Some(l2) = g.lookup(v, w) {
                    new.push(Edge { src: u.clone(), dest: w.clone(), label: l1.compose(l2) });
                }
            }
        }
        for e in new {
            g.insert_edge(e);
        }
    }
    g
}

/// `reflClos ns g`: edges `0 -> n -> n -> ∞` for every node.
fn refl_clos<R: Ord + Clone, F: Ord + Clone>(ns: &BTreeSet<Node<R, F>>, mut g: Graph<R, F>) -> Graph<R, F> {
    let mut all: BTreeSet<Node<R, F>> = g.g.keys().cloned().collect();
    all.extend(ns.iter().cloned());
    for n in all {
        g.insert_edge(Edge { src: Node::NodeZero, dest: n.clone(), label: Label::UNIT });
        g.insert_edge(Edge { src: n.clone(), dest: n.clone(), label: Label::UNIT });
        g.insert_edge(Edge { src: n, dest: Node::NodeInfty, label: Label::UNIT });
    }
    g
}

/// `implies h g`: every edge of `g` between rigids and constants is implied
/// by `h`.
fn implies<R: Ord + Clone, F: Ord + Clone>(h: &Graph<R, F>, g: &Graph<R, F>) -> bool {
    g.edges().into_iter().all(|e| {
        if matches!(e.src, Node::NodeZero) && !e.label.negative() {
            return true;
        }
        if matches!(e.dest, Node::NodeInfty) {
            return true;
        }
        if matches!(e.src, Node::NodeFlex(_)) || matches!(e.dest, Node::NodeFlex(_)) {
            return true;
        }
        if e.label.is_top() {
            return true;
        }
        match h.lookup(&e.src, &e.dest) {
            None => false,
            Some(l2) => l2.le(e.label),
        }
    })
}

/// `graphFromConstraints`.
fn graph_from_constraints<R: Ord + Clone, F: Ord + Clone>(cs: &[Constraint<R, F>]) -> Graph<R, F> {
    let mut g = Graph::empty();
    for c in cs {
        g.insert_edge(edge_from_constraint(c));
    }
    g
}

/// The solver's `Error`.
pub type Error = String;

/// The `WarshallSolver` `simplify1`: `S.simplify1` with an `Either` test.
fn simplify1_e<R, F>(
    f: &mut dyn FnMut(Constraint<R, F>) -> Result<Vec<Constraint<R, F>>, Error>,
    c: Constraint<R, F>,
) -> Result<Vec<Constraint<R, F>>, Error>
where
    R: Clone + PartialEq + std::fmt::Debug,
    F: Clone + std::fmt::Debug,
{
    let mut err: Option<Error> = None;
    let shown = format!("{c:?}");
    let r = simplify1(
        &mut |c| match f(c) {
            Ok(v) => Some(v),
            Err(e) => {
                err = Some(e);
                None
            }
        },
        c,
    );
    match r {
        Some(cs) => Ok(cs),
        // Upstream drops the test's own message here
        // (`either (const Nothing) Just . f`).
        None => {
            let _ = err;
            Err(format!("size constraint {shown} is inconsistent"))
        }
    }
}

/// `HypGraph`.
pub type HypGraph<R, F> = Graph<R, F>;

/// `hypGraph is hyps0`.
pub fn hyp_graph<R, F>(is: &BTreeSet<R>, hyps0: &[Constraint<R, F>]) -> Result<HypGraph<R, F>, Error>
where
    R: Ord + Clone + std::fmt::Debug,
    F: Ord + Clone + std::fmt::Debug,
{
    let mut hyps = Vec::new();
    for h in hyps0 {
        hyps.extend(simplify1_e(&mut |c| Ok(vec![c]), h.clone())?);
    }
    let ns: BTreeSet<Node<R, F>> = is.iter().map(|r| Node::NodeRigid(r.clone())).collect();
    let g = trans_clos(refl_clos(&ns, graph_from_constraints(&hyps)));
    if g.negative() {
        return Err("size hypotheses graph has negative loop".into());
    }
    Ok(g)
}

/// `hypConn hg n1 n2`.
fn hyp_conn<R: Ord + Clone, F: Ord + Clone>(hg: &HypGraph<R, F>, n1: &Node<R, F>, n2: &Node<R, F>) -> Label {
    if n1 == n2 {
        return Label::UNIT;
    }
    hg.lookup(n1, n2).unwrap_or(Label::LInf)
}

/// `simplifyWithHypotheses hg cons`.
fn simplify_with_hypotheses<R, F>(
    hg: &HypGraph<R, F>,
    cons: &[Constraint<R, F>],
) -> Result<Vec<Constraint<R, F>>, Error>
where
    R: Ord + Clone + std::fmt::Debug,
    F: Ord + Clone + std::fmt::Debug,
{
    let mut out = Vec::new();
    for c in cons {
        let mut test = |c: Constraint<R, F>| -> Result<Vec<Constraint<R, F>>, Error> {
            let e = edge_from_constraint(&c);
            let l2 = hyp_conn(hg, &e.src, &e.dest);
            if !l2.le(e.label) {
                return Err(format!("size constraint {c:?} not consistent with size hypotheses"));
            }
            Ok(vec![c])
        };
        out.extend(simplify1_e(&mut test, c.clone())?);
    }
    Ok(out)
}

/// `constraintGraph cons0 hg`.
pub fn constraint_graph<R, F>(cons0: &[Constraint<R, F>], hg: &HypGraph<R, F>) -> Result<Graph<R, F>, Error>
where
    R: Ord + Clone + std::fmt::Debug,
    F: Ord + Clone + std::fmt::Debug,
{
    let cons = simplify_with_hypotheses(hg, cons0)?;
    let g = trans_clos(graph_from_constraints(&cons));
    if g.negative() {
        return Err("size constraint graph has negative loops".into());
    }
    if !implies(hg, &g) {
        return Err("size constraint graph constrains size hypotheses".into());
    }
    Ok(g)
}

type Bound<R, F> = BTreeMap<F, BTreeSet<SizeExpr<R, F>>>;

/// `edgeToLowerBound`.
fn edge_to_lower_bound<R: Clone, F: Clone>(e: &Edge<R, F>) -> Option<(F, SizeExpr<R, F>)> {
    match (&e.src, &e.dest, e.label) {
        (Node::NodeZero, Node::NodeFlex(x), Label::Label(Cmp::Le, o)) if o >= 0 => {
            Some((x.clone(), SizeExpr::Const(0)))
        }
        (Node::NodeZero, Node::NodeFlex(x), Label::Label(Cmp::Lt, o)) if o >= 1 => {
            Some((x.clone(), SizeExpr::Const(0)))
        }
        (n1, Node::NodeFlex(x), l) => {
            let w = match l.to_weight() {
                Weight::Offset(k) => Weight::Offset(-k),
                Weight::Infinity => return None,
            };
            Some((x.clone(), expr_plus_weight(&n1.to_size_expr(), w)))
        }
        _ => None,
    }
}

/// `edgeToUpperBound`.
fn edge_to_upper_bound<R: Clone, F: Clone>(e: &Edge<R, F>) -> Option<(F, Cmp, SizeExpr<R, F>)> {
    match (&e.src, &e.dest, e.label) {
        (_, Node::NodeInfty, Label::Label(Cmp::Le, _)) => None,
        (Node::NodeFlex(x), Node::NodeInfty, Label::Label(Cmp::Lt, _)) => {
            Some((x.clone(), Cmp::Lt, SizeExpr::Infty))
        }
        (Node::NodeFlex(x), n2, l) => {
            Some((x.clone(), Cmp::Le, expr_plus_weight(&n2.to_size_expr(), l.to_weight())))
        }
        _ => None,
    }
}

/// `Bounds`.
struct Bounds<R, F> {
    lower: Bound<R, F>,
    upper: Bound<R, F>,
    must_be_finite: BTreeSet<F>,
}

/// `bounds g`.
fn bounds<R: Ord + Clone, F: Ord + Clone>(g: &Graph<R, F>) -> Result<Bounds<R, F>, Error> {
    let edges = g.edges();
    let mut lower: Bound<R, F> = BTreeMap::new();
    for e in &edges {
        match edge_to_lower_bound(e) {
            None | Some((_, SizeExpr::Flex(..))) => {}
            Some((x, a)) => {
                lower.entry(x).or_default().insert(a);
            }
        }
    }
    let mut upper: Bound<R, F> = BTreeMap::new();
    let mut fs = BTreeSet::new();
    for e in &edges {
        match edge_to_upper_bound(e) {
            None | Some((_, _, SizeExpr::Flex(..))) => {}
            Some((x, Cmp::Lt, SizeExpr::Infty)) => {
                fs.insert(x);
            }
            Some((x, Cmp::Le, a)) => {
                upper.entry(x).or_default().insert(a);
            }
            Some(_) => return Err("impossible: graphToUpperBounds".into()),
        }
    }
    Ok(Bounds { lower, upper, must_be_finite: fs })
}

/// `smallest hg ns`.
fn smallest<R: Ord + Clone, F: Ord + Clone>(hg: &HypGraph<R, F>, ns: &[Node<R, F>]) -> Vec<Node<R, F>> {
    if ns.contains(&Node::NodeZero) {
        return vec![Node::NodeZero];
    }
    ns.iter()
        .filter(|n| {
            if matches!(n, Node::NodeInfty) {
                return false;
            }
            !ns.iter().any(|n2| {
                *n != n2 && hg.lookup(n2, n).is_some_and(|l| l.to_weight() <= Weight::Offset(0))
            })
        })
        .cloned()
        .collect()
}

/// `largest hg ns`.
fn largest<R: Ord + Clone, F: Ord + Clone>(hg: &HypGraph<R, F>, ns: &[Node<R, F>]) -> Vec<Node<R, F>> {
    if ns.contains(&Node::NodeInfty) {
        return vec![Node::NodeInfty];
    }
    ns.iter()
        .filter(|n| {
            if matches!(n, Node::NodeZero) {
                return false;
            }
            !ns.iter().any(|n2| {
                *n != n2 && hg.lookup(n, n2).is_some_and(|l| l.to_weight() <= Weight::Offset(0))
            })
        })
        .cloned()
        .collect()
}

/// `commonSuccs hg srcs` (or `commonPreds` with `succ = false`).
fn common<R: Ord + Clone, F: Ord + Clone>(
    hg: &Graph<R, F>,
    ns: &[Node<R, F>],
    succ: bool,
) -> BTreeMap<Node<R, F>, Vec<Edge<R, F>>> {
    let mut maps = ns.iter().map(|n| {
        let es = if succ { hg.outgoing(n) } else { hg.incoming(n) };
        let mut m: BTreeMap<Node<R, F>, Vec<Edge<R, F>>> = BTreeMap::new();
        for e in es {
            let k = if succ { e.dest.clone() } else { e.src.clone() };
            m.insert(k, vec![e]);
        }
        m
    });
    let Some(mut acc) = maps.next() else { return BTreeMap::new() };
    for m in maps {
        acc = acc
            .into_iter()
            .filter_map(|(k, mut v)| {
                let w = m.get(&k)?;
                v.extend(w.iter().cloned());
                Some((k, v))
            })
            .collect();
    }
    acc
}

/// `lub'` and `glb'`: the sup (inf) of two different rigids or a rigid and
/// a constant, via the unique least common successor (greatest common
/// predecessor) in the hypotheses graph.
fn lub_glb_prime<R: Ord + Clone, F: Ord + Clone>(
    hg: &HypGraph<R, F>,
    (node1, n): (Node<R, F>, Offset),
    (node2, m): (Node<R, F>, Offset),
    is_lub: bool,
) -> Result<Option<SizeExpr<R, F>>, Error> {
    let cs = common(hg, &[node1.clone(), node2.clone()], is_lub);
    let keys: Vec<Node<R, F>> = cs.keys().cloned().collect();
    let picked = if is_lub { smallest(hg, &keys) } else { largest(hg, &keys) };
    let [n0] = picked.as_slice() else { return Ok(None) };
    let Some(es) = cs.get(n0) else { return Err("impossible: lub'/glb'".into()) };
    let [e1, e2] = es.as_slice() else { return Err("impossible: lub'/glb' edges".into()) };
    let o = e1.label.to_weight().plus_offset(n).max(e2.label.to_weight().plus_offset(m));
    Ok(Some(expr_plus_weight(&n0.to_size_expr(), o)))
}

/// `lub hg a1 a2`.
fn lub<R: Ord + Clone, F: Ord + Clone>(
    hg: &HypGraph<R, F>,
    a1: &SizeExpr<R, F>,
    a2: &SizeExpr<R, F>,
) -> Result<Option<SizeExpr<R, F>>, Error> {
    use SizeExpr::*;
    Ok(match (a1, a2) {
        (Flex(..), _) | (_, Flex(..)) => return Err("impossible: lub of a flexible".into()),
        (Infty, _) | (_, Infty) => Some(Infty),
        (Const(n), Const(m)) => Some(Const(*n.max(m))),
        (Const(n), Rigid(j, m)) => {
            if m >= n {
                Some(a2.clone())
            } else {
                return lub_glb_prime(hg, (Node::NodeZero, *n), (Node::NodeRigid(j.clone()), *m), true);
            }
        }
        (Rigid(i, n), Const(m)) => {
            if n >= m {
                Some(a1.clone())
            } else {
                return lub_glb_prime(hg, (Node::NodeRigid(i.clone()), *n), (Node::NodeZero, *m), true);
            }
        }
        (Rigid(i, n), Rigid(j, m)) => {
            if i == j {
                Some(Rigid(i.clone(), *n.max(m)))
            } else {
                return lub_glb_prime(hg, (Node::NodeRigid(i.clone()), *n), (Node::NodeRigid(j.clone()), *m), true);
            }
        }
    })
}

/// `glb hg a1 a2`.
fn glb<R: Ord + Clone, F: Ord + Clone>(
    hg: &HypGraph<R, F>,
    a1: &SizeExpr<R, F>,
    a2: &SizeExpr<R, F>,
) -> Result<Option<SizeExpr<R, F>>, Error> {
    use SizeExpr::*;
    Ok(match (a1, a2) {
        (Flex(..), _) | (_, Flex(..)) => return Err("impossible: glb of a flexible".into()),
        (Infty, _) => Some(a2.clone()),
        (_, Infty) => Some(a1.clone()),
        (Const(n), Const(m)) => Some(Const(*n.min(m))),
        (Const(n), Rigid(i, m)) => {
            if n <= m {
                Some(a1.clone())
            } else {
                return lub_glb_prime(hg, (Node::NodeZero, *n), (Node::NodeRigid(i.clone()), *m), false);
            }
        }
        (Rigid(i, n), Const(m)) => {
            if m <= n {
                Some(a2.clone())
            } else {
                return lub_glb_prime(hg, (Node::NodeRigid(i.clone()), *n), (Node::NodeZero, *m), false);
            }
        }
        (Rigid(i, n), Rigid(j, m)) => {
            if i == j {
                Some(Rigid(i.clone(), *n.min(m)))
            } else {
                return lub_glb_prime(hg, (Node::NodeRigid(i.clone()), *n), (Node::NodeRigid(j.clone()), *m), false);
            }
        }
    })
}

/// `findRigidBelow hg e`, for `e = Rigid i m` with `m < 0`.
fn find_rigid_below<R: Ord + Clone, F: Ord + Clone>(
    hg: &HypGraph<R, F>,
    e: &SizeExpr<R, F>,
) -> Result<Option<SizeExpr<R, F>>, Error> {
    let SizeExpr::Rigid(i, m) = e else { return Err("impossible: findRigidBelow".into()) };
    let m = *m;
    if m >= 0 {
        return Err("impossible: findRigidBelow".into());
    }
    let v = Node::NodeRigid(i.clone());
    let mut cands: Vec<(Node<R, F>, Offset)> = Vec::new();
    for e in hg.incoming(&v) {
        match e.label.to_weight() {
            Weight::Infinity => {}
            Weight::Offset(o) => {
                if o <= m {
                    cands.push((e.src, o));
                }
            }
        }
    }
    let (n, o) = match cands.as_slice() {
        [] => return Ok(None),
        [c] => c.clone(),
        _ => {
            // `List.maximumBy (compare `on` snd)`: the *last* maximum.
            let mut best: Option<(Node<R, F>, Offset)> = None;
            for c in cands.into_iter().filter(|c| c.0 != Node::NodeZero) {
                match &best {
                    Some(b) if b.1 > c.1 => {}
                    _ => best = Some(c),
                }
            }
            match best {
                Some(b) => b,
                None => return Err("impossible: maximumBy of an empty list".into()),
            }
        }
    };
    let offset = m - o;
    if offset < 0 {
        return Err("impossible: findRigidBelow offset".into());
    }
    Ok(Some(n.to_size_expr().plus(offset)))
}

/// `solveGraph pols hg g`.  All polarities are `Least` here (`Solve.hs`
/// passes `Map.empty`).
pub fn solve_graph<R, F>(hg: &HypGraph<R, F>, g: &Graph<R, F>) -> Result<Solution<R, F>, Error>
where
    R: Ord + Clone + std::fmt::Debug,
    F: Ord + Clone + std::fmt::Debug,
{
    let Bounds { lower, upper, must_be_finite } = bounds(g)?;
    let mut xs: BTreeSet<F> = lower.keys().cloned().collect();
    xs.extend(upper.keys().cloned());
    xs.extend(must_be_finite.iter().cloned());
    let mut sol = Solution::empty();
    for x in xs {
        let lx: Vec<SizeExpr<R, F>> = lower.get(&x).map(|s| s.iter().cloned().collect()).unwrap_or_default();
        let ux: Vec<SizeExpr<R, F>> = upper.get(&x).map(|s| s.iter().cloned().collect()).unwrap_or_default();
        let lb = match lx.split_first() {
            None => None,
            Some((a, rest)) => {
                let mut acc = Some(a.clone());
                for b in rest {
                    acc = match acc {
                        Some(a) => lub(hg, &a, b)?,
                        None => None,
                    };
                }
                match acc {
                    Some(l) => Some(l.truncate_offset()),
                    None => return Err(format!("inconsistent lower bound for {x:?}")),
                }
            }
        };
        let ub = match ux.split_first() {
            None => None,
            Some((a, rest)) => {
                let mut acc = Some(a.clone());
                for b in rest {
                    acc = match acc {
                        Some(a) => glb(hg, &a, b)?,
                        None => None,
                    };
                }
                match acc {
                    Some(l) if l.valid_offset() => Some(l),
                    Some(l) => match find_rigid_below(hg, &l)? {
                        Some(l2) => Some(l2),
                        None => return Err(format!("inconsistent upper bound for {x:?}")),
                    },
                    None => return Err(format!("inconsistent upper bound for {x:?}")),
                }
            }
        };
        let v = match (lb, ub) {
            (Some(l), None) => Some(l),
            (None, Some(u)) => Some(u),
            // `getPolarity pols x` is `Least`.
            (Some(l), Some(_)) => Some(l),
            (None, None) => None,
        };
        if let Some(v) = v {
            sol.the_solution.insert(x, v);
        }
    }
    Ok(sol)
}

/// `iterateSolver pols hg cs sol0`.  Iterative: each round solves at least
/// one flexible, which the substitution then removes.
pub fn iterate_solver<R, F>(
    hg: &HypGraph<R, F>,
    cs: &[Constraint<R, F>],
    sol0: Solution<R, F>,
) -> Result<Solution<R, F>, Error>
where
    R: Ord + Clone + std::fmt::Debug,
    F: Ord + Clone + std::fmt::Debug,
{
    let mut cs: Vec<Constraint<R, F>> = cs.to_vec();
    let mut acc = sol0;
    loop {
        let g = constraint_graph(&cs, hg)?;
        let sol = solve_graph(hg, &g)?;
        if sol.is_empty() {
            return Ok(acc);
        }
        cs = cs.iter().map(|c| sol.subst_constraint(c)).collect();
        let prev = sol.subst_solution(&acc);
        let mut next = sol.the_solution.clone();
        for (k, v) in prev.the_solution {
            if next.insert(k, v).is_some() {
                return Err("impossible: iterateSolver re-solved a flexible".into());
            }
        }
        acc = Solution { the_solution: next };
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type C = Constraint<u32, u32>;

    #[test]
    fn lower_bound_from_rigid() {
        // i < X  (one hypothesis-free rigid): X := i + 1.
        let hg: HypGraph<u32, u32> = hyp_graph(&[0].into_iter().collect(), &[]).unwrap();
        let cs: Vec<C> = vec![Constraint::new(SizeExpr::Rigid(0, 0), Cmp::Lt, SizeExpr::Flex(9, 0))];
        let sol = iterate_solver(&hg, &cs, Solution::empty()).unwrap();
        assert_eq!(sol.the_solution.get(&9), Some(&SizeExpr::Rigid(0, 1)));
    }

    #[test]
    fn x_below_i_below_x_is_inconsistent() {
        // X + 1 <= i  and  i <= X: negative loop.
        let hg: HypGraph<u32, u32> = hyp_graph(&[0].into_iter().collect(), &[]).unwrap();
        let cs: Vec<C> = vec![
            Constraint::new(SizeExpr::Flex(9, 1), Cmp::Le, SizeExpr::Rigid(0, 0)),
            Constraint::new(SizeExpr::Rigid(0, 0), Cmp::Le, SizeExpr::Flex(9, 0)),
        ];
        assert!(iterate_solver(&hg, &cs, Solution::empty()).is_err());
    }

    #[test]
    fn constraint_between_rigids_needs_hypothesis() {
        // j < i is only acceptable with the hypothesis j < i.
        let is: BTreeSet<u32> = [0, 1].into_iter().collect();
        let c: C = Constraint::new(SizeExpr::Rigid(0, 0), Cmp::Lt, SizeExpr::Rigid(1, 0));
        let hg0: HypGraph<u32, u32> = hyp_graph(&is, &[]).unwrap();
        assert!(constraint_graph(&[c.clone()], &hg0).is_err());
        let hg1: HypGraph<u32, u32> = hyp_graph(&is, &[c.clone()]).unwrap();
        assert!(constraint_graph(&[c], &hg1).is_ok());
    }
}
