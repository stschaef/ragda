//! Mirrors `Agda.Syntax.Concrete.Operators.Parser.Monad`, together with the
//! part of `Agda.Utils.Parser.MemoisedCPS` that it re-exports.
//!
//! This is the engine behind the mixfix parser: a memoising, continuation
//! passing parser following Johnson's *Memoization in Top-Down Parsing*, which
//! is what lets the generated grammar be left recursive (`_+_` at a given
//! precedence level is literally `postLefts ::= postLefts postLeft`) without
//! looping, and what keeps the whole thing polynomial rather than exponential.
//!
//! # What the algorithm does
//!
//! A parser is a function that, given the input, a position and a
//! *continuation*, calls the continuation once per way of parsing a prefix of
//! the input starting at that position.  There is no backtracking and no
//! result list threaded through the combinators; results are *pushed* to the
//! continuation as they are discovered.
//!
//! [`St::memoise`] wraps a parser in a table keyed by
//! `(position, `[`MemoKey`]`)`.  The first time a key is reached at a position
//! the body runs, and each result it produces is both recorded in the table and
//! forwarded to every continuation registered so far.  Every *later* time the
//! same key is reached at the same position the body is **not** re-run: the new
//! continuation is registered and immediately replayed against the results
//! recorded so far, and it will additionally be called for every result the
//! still-running body discovers later.  That last clause is what makes left
//! recursion work: the recursive call returns "nothing yet", the outer body
//! keeps going, and when it finally produces a result the recursive
//! continuation is woken up with it.
//!
//! # Complexity, and why the port keeps it
//!
//! This is the single biggest risk in porting the operator parser: a naive
//! backtracking translation does not merely get slower, it fails to terminate
//! on the left-recursive productions and blows up exponentially on the ones it
//! does terminate on.  So the argument is spelled out.
//!
//! Let `n` be the number of tokens in the `RawApp` being parsed and `K` the
//! number of distinct memoisation keys.  `K` is `2 + 2*L + 1` where `L` is the
//! number of precedence levels the expression's name parts actually reach:
//! `TopK`, `AppK`, `NonfixK`, and a `NodeK`/`PostLeftsK` pair per level.  `K`
//! is a function of the grammar, not of `n`.
//!
//! The two costs are:
//!
//! 1. **Body executions.**  The body of `memoise key` at position `i` runs at
//!    most once, ever, for each `(i, key)` pair, because the first thing
//!    [`St::memoise`] does is insert the entry — before running the body — so
//!    a re-entrant call (including the *left-recursive* one) takes the second
//!    branch.  That bounds body executions by `K * n`, each doing work
//!    proportional to the number of alternatives at that grammar node.
//! 2. **Continuation deliveries.**  Every other unit of work is one
//!    `k(g, st, j, r)` call, and the total is `Σ_entries |results| × |conts|`.
//!    `|conts|` is the number of syntactically distinct places that ask for
//!    that nonterminal at that position, which is again bounded by the grammar
//!    size; `|results|` is the number of distinct parses of that nonterminal
//!    ending at each position.  For an unambiguous grammar `|results|` is `1`
//!    per end position and the whole parse is `O(K² · n²)`; for an ambiguous
//!    one it is the number of parses, which is what the caller then reports as
//!    an ambiguity error.
//!
//! Both bounds are *the same expressions* as for the Haskell, because the port
//! keys the table identically (`(position, MemoKey)`), consults it identically
//! (check-then-insert-then-run, versus register-and-replay), and — crucially —
//! memoises **exactly the same set of parsers**: `TopK`, `AppK`, `NonfixK`,
//! `NodeK` and `PostLeftsK`, with `PreRightsK` deliberately *not* memoised
//! because upstream's `memoiseIfPrinting` is the identity when parsing.  Adding
//! a key would change which parses are found (see the note on subsumption
//! below); dropping one would reintroduce the blow-up.
//!
//! Without the table, each of the mutually recursive nonterminals would be
//! re-expanded once per enclosing alternative.  With `L` levels that is
//! `Ω(2^L)` per position — and `postLefts ::= postLefts postLeft` would not
//! terminate at all.
//!
//! The tests at the bottom of this module pin both halves down: a
//! left-recursive grammar that terminates and has a one-entry table at any
//! input size, and an ambiguous grammar whose table stays linear in `n` while
//! the number of parses grows as the Catalan numbers.
//!
//! Peak memory follows the same bounds: the table holds `O(K · n)` entries,
//! each holding its results and its continuation list, and the parsed values
//! are `Rc`-shared rather than copied into every entry that mentions them.
//!
//! The bounds above count *deliveries*, and are only the whole story if a
//! delivery is `O(1)`.  That is a property of the value type, not of this
//! module, and it is not free: `Expr` is a `Box` tree, so making a result an
//! operand of a larger result by *building* it copies the operand, and a
//! delivery costs the size of what it carries.  On an `infixr` chain the
//! parser produces `Θ(n²)` intermediate results, so that turned the `Θ(n²)`
//! into `Θ(n³)` and `Succeed/Issue1108.agda` did not finish.  The values this
//! table stores are therefore [`Val`](super::Val)s: `Rc`-shared records of the
//! build still to be done, exactly as lazy as upstream's thunks.
//!
//! # Deviation from the Haskell original
//!
//! * Upstream's `Parser k r tok a` is `forall b. Array tok -> Pos -> (Pos -> a
//!   -> M [b]) -> M [b]`: the continuation *returns* the list of final results,
//!   and `parse` instantiates `b` with the top-level result type.  That `forall
//!   b` cannot be expressed by a Rust trait object.  We drop it: the final
//!   results are accumulated in [`St::results`] by the outermost continuation
//!   instead of being returned up the call chain.  This is the standard
//!   answer-type-monomorphisation of a CPS parser and produces the results in
//!   the same order (see the ordering notes on [`St::memoise`]).
//! * `Agda.Utils.Parser.MemoisedCPS` is not ported as a standalone reusable
//!   combinator library; the operator parser is its only client, and a
//!   combinator library built from `Rc<dyn Fn>` closures would allocate a
//!   closure per grammar node per parse.  Instead the grammar is written out
//!   directly as mutually recursive functions in
//!   [`super`](crate::concrete::operators), and this module supplies only the
//!   memo table those functions consult.  The memoisation *behaviour* — which
//!   is the part that matters for complexity and for which parses are found —
//!   is a line-by-line port of `memoise`.
//! * `ParserWithGrammar`, `doc`, `annotate` and `grammar` are not ported.  They
//!   exist only to pretty-print the generated grammar under the `DEBUG_PARSING`
//!   cabal flag; with the flag off (the default, and how every released Agda is
//!   built) `annotate` is the identity, `grammar` returns the empty document
//!   and `memoiseIfPrinting` is the identity.  We therefore also drop
//!   `memoiseIfPrinting`, whose one call site (`PreRightsK`) is *not* memoised
//!   when parsing; [`MemoKey::PreRightsK`] is kept so that the key space can be
//!   diffed against upstream.

use crate::fixity::PrecedenceLevel;
use rustc_hash::FxHashMap;
use std::collections::BTreeMap;
use std::marker::PhantomData;
use std::rc::Rc;

/// A position in the token list.
///
/// Deviation: upstream uses an unboxed `Int#`.  A `u32` is enough — the input
/// is one `RawApp`, never a whole file — and halves the size of a table key.
pub type Pos = u32;

/* -------------------------------------------------------------------------- */
/* Memoisation keys                                                           */
/* -------------------------------------------------------------------------- */

/// `PrecedenceKey`: a precedence level, tagged with which of the two parsers
/// generated for that level is meant.
///
/// Upstream this is `PrecKey !Bool !PrecedenceLevel` with bidirectional
/// patterns `LeftPK` (`True`) and `RightPK` (`False`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PrecedenceKey {
    /// `True` in `PrecKey`, i.e. the `LeftPK` pattern: an *unrelated*
    /// operator, numbered rather than levelled.
    pub left: bool,
    /// The precedence level, or the operator's index among the unrelated
    /// operators when `left` is set.
    pub level: PrecedenceLevel,
}

impl PrecedenceKey {
    /// `LeftPK l`.
    pub const fn left(level: PrecedenceLevel) -> PrecedenceKey {
        PrecedenceKey { left: true, level }
    }

    /// `RightPK l`.
    pub const fn right(level: PrecedenceLevel) -> PrecedenceKey {
        PrecedenceKey { left: false, level }
    }
}

/// Memoisation keys.
///
/// Every memoised parser must be annotated with a *unique* key; parametrised
/// parsers must use distinct keys for distinct inputs.  The uniqueness
/// obligation is upstream's and is preserved here: `NodeK`/`PostLeftsK` are
/// parametrised by a [`PrecedenceKey`] that is distinct per precedence level,
/// and the three remaining keys name the three unparametrised nonterminals.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MemoKey {
    /// One precedence level of the operator grammar (`mkP`).
    NodeK(PrecedenceKey),
    /// The left-recursive left-associative/postfix parser of a level.
    PostLeftsK(PrecedenceKey),
    /// The right-recursive right-associative/prefix parser of a level.
    ///
    /// Only used for printing upstream (`memoiseIfPrinting`); see the module
    /// deviation note.  Kept so the key space matches.
    PreRightsK(PrecedenceKey),
    /// The whole expression parser.
    TopK,
    /// Function application.
    AppK,
    /// Closed (nonfix) notations and atoms.
    NonfixK,
}

/* -------------------------------------------------------------------------- */
/* The parser state                                                           */
/* -------------------------------------------------------------------------- */

/// A continuation: what to do with one way of parsing a prefix of the input.
///
/// `G` is the read-only context (the generated grammar plus the input), `V` the
/// type of memoised values, and `T` the type this particular continuation
/// consumes.  Only `T == V` continuations can be stored in the table.
///
/// The context is *passed in* rather than captured, so that a continuation
/// never borrows the grammar and can live in the table.
pub type Cont<G, V, T> = Rc<dyn Fn(&G, &mut St<G, V>, Pos, &T)>;

/// One entry of the memo table.
struct Entry<G, V> {
    /// Results found so far, grouped by the position they end at.
    ///
    /// Deviation: upstream is `IntMap [r]` with results *prepended*, and the
    /// replay walks the map in ascending key order and each list head first.
    /// A `Vec` per position appended to and walked in reverse reproduces that
    /// order exactly without the `O(n)` prepend.
    results: BTreeMap<Pos, Vec<V>>,
    /// Continuations waiting on this entry, oldest first.
    ///
    /// Upstream prepends (`k : ks`) and walks head first; we append and walk in
    /// reverse.  The order is load bearing: see upstream's note `[Reverse ks?]`.
    conts: Vec<Cont<G, V, V>>,
}

/// The parser state: the memo table plus the accumulated top-level results.
pub struct St<G, V> {
    table: FxHashMap<(Pos, MemoKey), Entry<G, V>>,
    /// Complete parses of the whole input, in the order they were found.
    results: Vec<V>,
    /// The length of the input; a parse counts only if it ends here.
    n: Pos,
    /// Deliveries made by `memoise`; instrumentation for the complexity
    /// tests, with no upstream counterpart.
    deliveries: u64,
    _ctx: PhantomData<fn(&G)>,
}

impl<G, V> St<G, V> {
    /// A fresh state for an input of `n` tokens.
    pub fn new(n: Pos) -> St<G, V> {
        St {
            table: FxHashMap::default(),
            results: Vec::new(),
            n,
            deliveries: 0,
            _ctx: PhantomData,
        }
    }

    /// The length of the input.
    pub fn input_len(&self) -> Pos {
        self.n
    }

    /// The number of `(position, key)` pairs whose body has been run.
    ///
    /// Exposed for the complexity tests; there is no upstream counterpart.
    pub fn memo_entries(&self) -> usize {
        self.table.len()
    }

    /// The number of results recorded across all memo entries.
    ///
    /// Exposed for the complexity tests; there is no upstream counterpart.
    pub fn memo_results(&self) -> usize {
        self.table
            .values()
            .map(|e| e.results.values().map(Vec::len).sum::<usize>())
            .sum()
    }

    /// The number of `(result, continuation)` pairs delivered by
    /// [`St::memoise`].
    ///
    /// Exposed for the complexity tests; there is no upstream counterpart.
    pub fn memo_deliveries(&self) -> u64 {
        self.deliveries
    }
}

impl<G: 'static, V: Clone + 'static> St<G, V> {
    /// The continuation that accepts a complete parse.
    ///
    /// Upstream this is the lambda inside `parse`:
    /// `\j x -> if I# j == n then return [x] else return []`.
    pub fn accept(&self) -> Cont<G, V, V> {
        Rc::new(|_g, st, j, r| {
            if j == st.n {
                st.results.push(r.clone());
            }
        })
    }

    /// The complete parses found so far, in order.
    pub fn take_results(&mut self) -> Vec<V> {
        std::mem::take(&mut self.results)
    }

    /// Memoises a parser.  A line-by-line port of `MemoisedCPS.memoise`.
    ///
    /// `body` is the parser being wrapped; it is handed a continuation that
    /// records its results.  `k` is the continuation of *this* call.
    ///
    /// Note that, exactly as upstream, results are **not** checked for
    /// subsumption.  Parsing the empty string with `S ::= ε | ε` therefore
    /// succeeds twice — which is precisely the behaviour the ambiguity check in
    /// [`super`](crate::concrete::operators) relies on — and cyclic grammars
    /// such as `S ::= S | ε` do not terminate.  The generated operator grammar
    /// is never cyclic, because every alternative of a recursive nonterminal
    /// consumes at least one token before recursing.
    pub fn memoise(
        &mut self,
        g: &G,
        key: MemoKey,
        pos: Pos,
        k: Cont<G, V, V>,
        body: impl FnOnce(&G, &mut St<G, V>, Pos, Cont<G, V, V>),
    ) {
        let tk = (pos, key);
        match self.table.get_mut(&tk) {
            // Not seen yet: register `k`, then run the body.
            None => {
                self.table.insert(
                    tk,
                    Entry {
                        results: BTreeMap::new(),
                        conts: vec![k],
                    },
                );
                let record: Cont<G, V, V> = Rc::new(move |g, st, j, r| {
                    // Re-read the entry: `conts` may have grown while the body
                    // was running (that is exactly the left-recursive case).
                    let entry = st
                        .table
                        .get_mut(&tk)
                        .expect("memo entry disappeared while its body was running");
                    entry.results.entry(j).or_default().push(r.clone());
                    let ks: Vec<Cont<G, V, V>> = entry.conts.clone();
                    st.deliveries += ks.len() as u64;
                    for k in ks.iter().rev() {
                        k(g, st, j, r);
                    }
                });
                body(g, self, pos, record);
            }
            // Seen: register `k` and replay the results found so far.  Any
            // further result will reach `k` through `record` above.
            Some(entry) => {
                entry.conts.push(k.clone());
                let rs: Vec<(Pos, V)> = entry
                    .results
                    .iter()
                    .flat_map(|(j, rs)| rs.iter().rev().map(move |r| (*j, r.clone())))
                    .collect();
                self.deliveries += rs.len() as u64;
                for (j, r) in &rs {
                    k(g, self, *j, r);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type V = Rc<String>;
    type G = Vec<char>;
    type S = St<G, V>;

    fn tok(g: &G, i: Pos) -> Option<char> {
        g.get(i as usize).copied()
    }

    /// `E ::= E '+' E | 'a'`, the standard finitely-but-badly ambiguous
    /// grammar: `n` operators admit the `n`th Catalan number of parses.
    fn ambiguous(g: &G, st: &mut S, pos: Pos, k: Cont<G, V, V>) {
        st.memoise(g, MemoKey::TopK, pos, k, |g, st, pos, k| {
            let k1 = k.clone();
            ambiguous(
                g,
                st,
                pos,
                Rc::new(move |g: &G, st: &mut S, p1, l: &V| {
                    if tok(g, p1) != Some('+') {
                        return;
                    }
                    let l = l.clone();
                    let k1 = k1.clone();
                    ambiguous(
                        g,
                        st,
                        p1 + 1,
                        Rc::new(move |g: &G, st: &mut S, p2, r: &V| {
                            k1(g, st, p2, &Rc::new(format!("({l}+{r})")));
                        }),
                    );
                }),
            );
            if tok(g, pos) == Some('a') {
                k(g, st, pos + 1, &Rc::new("a".to_string()));
            }
        })
    }

    /// `L ::= L '+' 'a' | 'a'`: left recursive, and not memoised anywhere else,
    /// so it loops forever without the table.
    fn left_recursive(g: &G, st: &mut S, pos: Pos, k: Cont<G, V, V>) {
        st.memoise(g, MemoKey::AppK, pos, k, |g, st, pos, k| {
            let k1 = k.clone();
            left_recursive(
                g,
                st,
                pos,
                Rc::new(move |g: &G, st: &mut S, p1, l: &V| {
                    if tok(g, p1) != Some('+') || tok(g, p1 + 1) != Some('a') {
                        return;
                    }
                    k1(g, st, p1 + 2, &Rc::new(format!("({l}+a)")));
                }),
            );
            if tok(g, pos) == Some('a') {
                k(g, st, pos + 1, &Rc::new("a".to_string()));
            }
        })
    }

    fn run(input: &str, p: fn(&G, &mut S, Pos, Cont<G, V, V>)) -> (Vec<String>, usize) {
        let g: G = input.chars().collect();
        let mut st: S = St::new(g.len() as Pos);
        let acc = st.accept();
        p(&g, &mut st, 0, acc);
        (
            st.take_results().iter().map(|r| (**r).clone()).collect(),
            st.memo_entries(),
        )
    }

    fn chain(n: usize) -> String {
        std::iter::repeat("a")
            .take(n + 1)
            .collect::<Vec<_>>()
            .join("+")
    }

    #[test]
    fn left_recursion_terminates_and_associates_left() {
        let (rs, entries) = run("a+a+a", left_recursive);
        assert_eq!(rs, vec!["((a+a)+a)".to_string()]);
        // The nonterminal is only ever entered at position 0.
        assert_eq!(entries, 1);
    }

    #[test]
    fn every_parse_is_found() {
        // Catalan numbers: results are not deduplicated, exactly as upstream.
        for (n, c) in [(0usize, 1usize), (1, 1), (2, 2), (3, 5), (4, 14), (5, 42)] {
            let (rs, _) = run(&chain(n), ambiguous);
            assert_eq!(rs.len(), c, "n = {n}");
        }
    }

    /// The point of the module: the *table* stays linear even when the number
    /// of parses is exponential.  Without memoisation the parser would take
    /// time proportional to the number of parses at every nesting depth.
    #[test]
    fn the_table_is_linear_in_the_input() {
        // The ambiguous grammar: one entry per position a term can start at,
        // however many parses that position ends up having.
        for n in [1usize, 2, 4, 8] {
            let (_, entries) = run(&chain(n), ambiguous);
            assert_eq!(entries, n + 1, "n = {n}");
        }
        // The unambiguous left-recursive one, at a size that a backtracking
        // parser could not reach.
        for n in [16usize, 64, 256, 1024] {
            let (rs, entries) = run(&chain(n), left_recursive);
            assert_eq!(rs.len(), 1, "n = {n}");
            assert_eq!(entries, 1, "n = {n}");
        }
    }

    /// 12 operators is 208 012 parses, found in well under a second, from a
    /// 13-entry table.
    #[test]
    fn a_deeply_ambiguous_grammar_is_still_tractable() {
        // Thread CPU time: a wall-clock bound fails under load.
        let ((rs, entries), took) = agda_utils::time::measure_cpu_time(|| run(&chain(12), ambiguous));
        assert_eq!(rs.len(), 208_012);
        assert_eq!(entries, 13);
        assert!(took.as_secs() < 20, "took {took:?}");
    }

    #[test]
    fn keys_are_distinguished_by_level_and_side() {
        let l = PrecedenceLevel::new(20.0);
        assert_ne!(PrecedenceKey::left(l), PrecedenceKey::right(l));
        assert_ne!(
            MemoKey::NodeK(PrecedenceKey::right(l)),
            MemoKey::PostLeftsK(PrecedenceKey::right(l))
        );
        assert_ne!(
            MemoKey::NodeK(PrecedenceKey::right(l)),
            MemoKey::NodeK(PrecedenceKey::right(PrecedenceLevel::new(21.0)))
        );
    }
}
