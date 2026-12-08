//! `Agda.TypeChecking.Positivity.Warnings`, and the `reason` of
//! `checkStrictlyPositive` (`Positivity.hs:161`): the walk round the
//! occurrence graph that `NotStrictlyPositive d ocs` explains.
//!
//! Upstream keeps these definitions "only to represent and render positivity
//! warnings" (András, 2026-03-11): the graph is converted to a generic one
//! (`toGenericGraph`, `OccurrenceAnalysis.hs:217`), each edge labelled with a
//! singleton sequence of [`WOccursWhere`], and `productOfEdgesInBoundedWalk`
//! multiplies the labels of one shortest walk from the type back to itself.
//! Everything here is a transcription; the order of every list is upstream's
//! `Map`/`Seq` order, because the walk chosen (the first shortest) depends on
//! it.

use std::collections::{BTreeMap, VecDeque};

use agda_syntax::common::NameId;
use agda_syntax::position::Range;

use super::graph::OccGraph;
use super::occurrence::{Node, Occurrence, OccursWhere, Step};
use crate::syntax_internal::QNameId;

/// `W.OccursWhere r ws1 ws2`: the context steps `ws1` and the main steps
/// `ws2`, each read left to right (root first).  `MutDefArg` is `DefArg`
/// here, as `convPath` makes it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct WOccursWhere {
    pub range: Range,
    pub context: Vec<Step>,
    pub main: Vec<Step>,
    /// [`OccursWhere::ordinal`], which stands in for `range`.
    pub ordinal: u32,
}

/// `convPath rng path` (`OccurrenceAnalysis.hs:224`): the steps after the
/// last `MutDefArg` (that one included, as a `DefArg`) are the main
/// sequence, the ones before it the context.
pub fn conv_path(w: &OccursWhere) -> WOccursWhere {
    let steps = w.path.steps();
    let w_of = |s: Step| match s {
        Step::MutDefArg(q, i) => Step::DefArg(q, i),
        s => s,
    };
    let (context, main) = match steps.iter().rposition(|s| matches!(s, Step::MutDefArg(..))) {
        Some(k) => (
            steps[..k].iter().copied().map(w_of).collect(),
            steps[k..].iter().copied().map(w_of).collect(),
        ),
        None => (Vec::new(), steps),
    };
    WOccursWhere { range: w.range.clone(), context, main, ordinal: w.ordinal }
}

/// `instance Ord Node` (derived: `DefNode < ArgNode`) over `instance Ord
/// QName` (by `nameId`): the key `Map Node` sorts by.
type NodeKey = (u8, NameId, u32);

/// `reason JustPos` (`Positivity.hs:161-166`):
///
/// ```haskell
/// reason bound =
///   case W.productOfEdgesInBoundedWalk
///          (\(Edge o _) -> o) ggeneric' (DefNode q) (DefNode q) bound of
///     Just (Edge _ how) -> how
///     Nothing           -> __IMPOSSIBLE__
/// ```
///
/// with `ggeneric' = fmap (fmap DS.singleton) (toGenericGraph g)`, so the
/// result is the edges' witnesses along the walk, in walk order (`otimes`
/// is `w1 <> w2`), each here with the source and target of its edge.
/// `name_id` gives a name's `nameId`.  `None` where upstream is
/// `__IMPOSSIBLE__` (no such walk).
pub fn reason(
    g: &OccGraph,
    q: QNameId,
    name_id: &dyn Fn(QNameId) -> NameId,
) -> Option<Vec<(WOccursWhere, Node, Node)>> {
    let key = |n: Node| -> NodeKey {
        match n {
            Node::DefNode(q) => (0, name_id(q), 0),
            Node::ArgNode(q, i) => (1, name_id(q), i),
        }
    };
    // `edges g`: `Map.assocs` of sources, then of targets.
    let mut edges: Vec<(NodeKey, NodeKey, Occurrence, (WOccursWhere, Node, Node))> = g
        .adjacency_list()
        .into_iter()
        .map(|(s, t, e)| (key(s), key(t), e.occurrence, (conv_path(&e.witness), s, t)))
        .collect();
    edges.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)));
    let walk = walk_product(&edges, key(Node::DefNode(q)), Occurrence::JustPos)?;
    Some(walk.into_iter().map(|i| edges[i].3.clone()).collect())
}

/// `productOfEdgesInBoundedWalk occ g u v bound` (`Positivity/Warnings.hs:122`)
/// over the edge list `edges` (in `edges g` order), for the one bound
/// `checkStrictlyPositive` asks about, from `u` back to `u`.
fn walk_product<L>(
    edges: &[(NodeKey, NodeKey, Occurrence, L)],
    u: NodeKey,
    bound: Occurrence,
) -> Option<Vec<usize>> {
    // `boundToEverySome`, the `JustPos` row:
    // `[((/= Unused), (`elem` [Mixed, JustNeg, JustPos]))]`.
    if bound != Occurrence::JustPos {
        return None;
    }
    let every = |o: Occurrence| o != Occurrence::Unused;
    let some = |o: Occurrence| matches!(o, Occurrence::Mixed | Occurrence::JustNeg | Occurrence::JustPos);
    // `walkSatisfying every some g u u`.
    let every_edges: Vec<usize> = (0..edges.len()).filter(|&i| every(edges[i].2)).collect();
    // `fromEdges everyEdges` and its transpose, as `Map n (Map n e)`.
    let mut fwd: BTreeMap<NodeKey, BTreeMap<NodeKey, usize>> = BTreeMap::new();
    let mut bwd: BTreeMap<NodeKey, BTreeMap<NodeKey, usize>> = BTreeMap::new();
    for &i in &every_edges {
        let (s, t) = (edges[i].0, edges[i].1);
        fwd.entry(s).or_default().insert(t, i);
        bwd.entry(t).or_default().insert(s, i);
    }
    let from_reaches = reachable_from(&fwd, u);
    let reaches_to = reachable_from(&bwd, u);
    let mut best: Option<(usize, Vec<usize>)> = None;
    for &i in &every_edges {
        if !some(edges[i].2) {
            continue;
        }
        let (Some(p1), Some(p2)) = (from_reaches.get(&edges[i].0), reaches_to.get(&edges[i].1)) else {
            continue;
        };
        let l = p1.len() + p2.len();
        // `List.minimumBy (compare `on` fst)`: the first of the shortest.
        if best.as_ref().is_none_or(|(b, _)| l < *b) {
            let mut walk = p1.clone();
            walk.push(i);
            walk.extend(p2.iter().rev().copied());
            best = Some((l, walk));
        }
    }
    best.map(|(_, walk)| walk)
}

/// `reachableFrom g n` (`Unidirectional.hs:817`): for each node reachable
/// from `n`, the edges of the walk the breadth-first search found to it.
///
/// ```haskell
/// bfs q map = case Seq.viewl q of
///   (u, p) Seq.:< q ->
///     if u `Map.member` map then bfs q map
///     else bfs (foldr (flip (Seq.|>)) q [ (v, p Seq.|> Edge u v e) | (v, e) <- neighbours u g ])
///              (Map.insert u (Seq.length p, toList p) map)
/// ```
///
/// `foldr (flip (|>))` enqueues the neighbours last first.
fn reachable_from(
    g: &BTreeMap<NodeKey, BTreeMap<NodeKey, usize>>,
    n: NodeKey,
) -> BTreeMap<NodeKey, Vec<usize>> {
    let mut map: BTreeMap<NodeKey, Vec<usize>> = BTreeMap::new();
    let mut q: VecDeque<(NodeKey, Vec<usize>)> = VecDeque::new();
    q.push_back((n, Vec::new()));
    while let Some((u, p)) = q.pop_front() {
        if map.contains_key(&u) {
            continue;
        }
        if let Some(ns) = g.get(&u) {
            for (&v, &e) in ns.iter().rev() {
                let mut p2 = p.clone();
                p2.push(e);
                q.push_back((v, p2));
            }
        }
        map.insert(u, p);
    }
    map
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::positivity::occurrence::OccursPath;

    fn k(i: u64) -> NodeKey {
        (0, NameId(i, Default::default()), 0)
    }

    fn w(n: u32) -> WOccursWhere {
        WOccursWhere { range: Range::None, context: Vec::new(), main: vec![Step::InClause(n)], ordinal: 0 }
    }

    /// The shortest walk wins over an earlier, longer one; the labels come
    /// out in walk order.
    #[test]
    fn the_first_shortest_walk_is_multiplied() {
        use Occurrence::*;
        let edges = vec![
            (k(1), k(2), StrictPos, w(0)),
            (k(1), k(3), JustNeg, w(1)),
            (k(2), k(3), StrictPos, w(2)),
            (k(3), k(1), StrictPos, w(3)),
        ];
        let r = walk_product(&edges, k(1), JustPos).expect("a walk");
        assert_eq!(r.into_iter().map(|i| edges[i].3.clone()).collect::<Vec<_>>(), vec![w(1), w(3)]);
    }

    #[test]
    fn no_negative_edge_no_walk() {
        use Occurrence::*;
        let edges = vec![(k(1), k(1), StrictPos, w(0))];
        assert_eq!(walk_product(&edges, k(1), JustPos), None);
    }

    #[test]
    fn conv_path_splits_at_the_last_mutual_argument() {
        let q = QNameId(7);
        let p = OccursPath::from_steps(&[
            Step::InDefOf(q),
            Step::MutDefArg(q, 1),
            Step::LeftOfArrow,
            Step::MutDefArg(q, 0),
            Step::InClause(2),
        ]);
        let c = conv_path(&OccursWhere::new(Range::None, p));
        assert_eq!(c.context, vec![Step::InDefOf(q), Step::DefArg(q, 1), Step::LeftOfArrow]);
        assert_eq!(c.main, vec![Step::DefArg(q, 0), Step::InClause(2)]);
    }
}
