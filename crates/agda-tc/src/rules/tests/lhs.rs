//! Tests for [`crate::rules::lhs`].
//!
//! # Why the negative tests come first here too
//!
//! Pattern matching is the easiest place in a type checker to introduce a
//! silent wrong accept, and none of the three ways to do it produces a visible
//! symptom: a dot pattern whose `equalTerm` is skipped, a constructor position
//! silently "forced", and an absurd pattern admitted at an inhabited type.  The
//! last is a proof of anything from nothing.  Each has a test below, and each
//! is expected to *fail to check* — either as a `TypeError` or as an honest
//! `NotImplemented`, never as `Ok`.

use super::{check_source, Tally};

/* -------------------------------------------------------------------------- */
/* The `test/Fail` oracle                                                     */
/* -------------------------------------------------------------------------- */

/// Which of `~/agda/test/Fail`'s 1900 cases does this driver check *clean*?
///
/// Every one of them must fail under real `agda`.  The driver is not `agda` —
/// it checks signatures and clauses and nothing else, so a file that fails for
/// a coverage, termination or positivity reason will look clean here whatever
/// this module does.  The number is therefore not meaningful on its own; the
/// **delta** across a change is.  The test prints one filename per line so that
/// two runs can be diffed mechanically:
///
/// ```text
/// cargo test -p agda-tc --release -- --ignored --nocapture fail_corpus_clean
/// ```
#[test]
#[ignore = "corpus sweep: measurement, not a regression test"]
fn fail_corpus_clean() {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(fail_corpus_clean_go)
        .expect("spawn")
        .join()
        .expect("the sweep");
}

fn fail_corpus_clean_go() {
    let dir = std::path::Path::new(&std::env::var("HOME").unwrap()).join("agda/test/Fail");
    let mut files: Vec<std::path::PathBuf> = std::fs::read_dir(&dir)
        .expect("the Agda test suite is at ~/agda/test/Fail")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "agda"))
        .collect();
    files.sort();

    let mut clean: Vec<String> = Vec::new();
    let (mut rejected, mut inconclusive) = (0usize, 0usize);
    for path in &files {
        let Ok(src) = std::fs::read_to_string(path) else {
            continue;
        };
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || {
                let _ = tx.send(std::panic::catch_unwind(std::panic::AssertUnwindSafe(
                    || check_source(&src),
                )));
            })
            .expect("spawn");
        let Ok(Ok(Ok(t))) = rx.recv_timeout(std::time::Duration::from_secs(10)) else {
            inconclusive += 1;
            continue;
        };
        if t.units() == 0 {
            inconclusive += 1;
        } else if t.ok() == t.units() {
            clean.push(name);
        } else {
            rejected += 1;
        }
    }
    println!("FAILCORPUS files={} rejected={rejected} inconclusive={inconclusive} clean={}",
        files.len(), clean.len());
    for c in &clean {
        println!("CLEAN {c}");
    }
}

/// Every unit checks.
#[track_caller]
fn expect_all_ok(src: &str) -> Tally {
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert!(t.units() > 0, "the fixture has no checkable units");
    assert_eq!(
        t.ok(),
        t.units(),
        "expected every unit to check: {:?}",
        t.outcomes
    );
    t
}

/// At least one unit fails, for any reason at all.  This is the shape a
/// *soundness* test takes when the port's answer is allowed to be
/// `NotImplemented`: what matters is that it is not `Ok`.
#[track_caller]
fn expect_not_accepted(src: &str) -> Tally {
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert!(t.units() > 0, "the fixture has no checkable units");
    assert!(
        t.ok() < t.units(),
        "WRONG ACCEPT: every unit checked.  outcomes = {:?}",
        t.outcomes
    );
    t
}

const BOOL: &str = "data Bool : Set where\n  true  : Bool\n  false : Bool\n";
const NAT: &str = "data N : Set where\n  zero : N\n  suc  : N -> N\n";
const EMPTY: &str = "data Empty : Set where\n";

#[test]
fn a_constructor_pattern_is_a_checkable_unit() {
    expect_all_ok(&format!(
        "module M where\n{BOOL}not : Bool -> Bool\nnot true  = false\nnot false = true\n"
    ));
}

#[test]
fn nested_constructor_patterns_check() {
    // `suc (suc n)` needs `updateProblemEqs` to decompose the equation the
    // first split leaves behind.
    expect_all_ok(&format!(
        "module M where\n{NAT}\
         pred2 : N -> N\n\
         pred2 zero          = zero\n\
         pred2 (suc zero)    = zero\n\
         pred2 (suc (suc n)) = n\n"
    ));
}

#[test]
fn a_pattern_variable_under_a_constructor_is_in_scope_on_the_right() {
    expect_all_ok(&format!(
        "module M where\n{NAT}pred : N -> N\npred zero    = zero\npred (suc n) = n\n"
    ));
}

#[test]
fn a_wildcard_under_a_constructor_checks() {
    expect_all_ok(&format!(
        "module M where\n{NAT}isZero : N -> N\nisZero zero    = zero\nisZero (suc _) = zero\n"
    ));
}

#[test]
fn an_as_pattern_binds_the_whole_pattern() {
    expect_all_ok(&format!(
        "module M where\n{NAT}idsuc : N -> N\nidsuc zero      = zero\nidsuc x@(suc _) = x\n"
    ));
}

#[test]
fn implicit_arguments_are_inserted_before_a_constructor_pattern() {
    expect_all_ok(&format!(
        "module M where\n{BOOL}k : {{A : Set}} -> Bool -> A -> A\nk true  x = x\nk false x = x\n"
    ));
}

#[test]
fn an_absurd_pattern_at_an_empty_type_checks() {
    expect_all_ok(&format!(
        "module M where\n{EMPTY}{NAT}magic : Empty -> N\nmagic ()\n"
    ));
}

/// **Soundness.**  An absurd pattern is an assertion that the type is empty.
/// Accepting it at an inhabited type gives a function that claims to be total
/// while covering nothing; once the coverage checker exists that is a proof of
/// `N` from nothing.
#[test]
fn an_absurd_pattern_at_an_inhabited_type_is_not_accepted() {
    expect_not_accepted(&format!("module M where\n{NAT}bad : N -> N\nbad ()\n"));
}

/// **Soundness.**  An omitted right-hand side with no absurd pattern:
/// upstream's `AbsurdPatternRequiresAbsurdClause`.
#[test]
fn an_omitted_right_hand_side_without_an_absurd_pattern_is_not_accepted() {
    expect_not_accepted(&format!("module M where\n{NAT}bad : N -> N\nbad x\n"));
}

/// **Soundness.**  A right-hand side *with* an absurd pattern.
#[test]
fn an_absurd_pattern_with_a_right_hand_side_is_not_accepted() {
    expect_not_accepted(&format!(
        "module M where\n{EMPTY}{NAT}bad : Empty -> N\nbad () = zero\n"
    ));
}

/// **Soundness.**  A constructor of the wrong data type must not be admitted:
/// admitting it would bind its arguments at types taken from somewhere else.
#[test]
fn a_constructor_from_another_datatype_is_not_accepted() {
    expect_not_accepted(&format!(
        "module M where\n{BOOL}{NAT}bad : Bool -> N\nbad zero = zero\nbad true = zero\n"
    ));
}

/// **Soundness.**  A dot pattern is checked with `checkExpr` *and* compared
/// with `equalTerm` against the term the position actually received.  Dropping
/// the comparison — the easiest thing to get wrong — would let `.zero` stand
/// for a variable the unifier never determined.
#[test]
fn a_dot_pattern_that_does_not_match_its_instantiation_is_not_accepted() {
    expect_not_accepted(&format!("module M where\n{NAT}bad : N -> N\nbad .zero = zero\n"));
}

/// A dot pattern at a position the unifier *did* determine.
///
/// This used to be `expect_not_accepted` with a note saying it should be
/// flipped when the `Solution` step landed.  It has: the index equation is
/// `suc n' =?= n` with `n` flexible, `Solution` instantiates the telescope and
/// the dot pattern is then checked against `suc m`.  Verified against real
/// `agda` 2.9.0, which accepts the same source.
#[test]
fn an_index_refining_dot_pattern_is_solved() {
    expect_all_ok(
        "module M where\n\
         data N : Set where\n  zero : N\n  suc  : N -> N\n\
         data Fin : N -> Set where\n  fz : {n : N} -> Fin (suc n)\n\
         f : (n : N) -> Fin n -> N\n\
         f .(suc m) (fz {m}) = m\n",
    );
}

/// **Soundness.**  The other half of the pair above: the dot pattern must be
/// *compared*, not believed.  `.zero` where the unifier determined `suc m` is
/// a rejection, and it is one that only exists now that the unifier determines
/// anything at all.
#[test]
fn an_index_refining_dot_pattern_with_the_wrong_value_is_not_accepted() {
    expect_not_accepted(
        "module M where\n\
         data N : Set where\n  zero : N\n  suc  : N -> N\n\
         data Fin : N -> Set where\n  fz : {n : N} -> Fin (suc n)\n\
         f : (n : N) -> Fin n -> N\n\
         f .zero (fz {m}) = m\n",
    );
}

const K_SRC: &str = "module M where\n\
     data _==_ {A : Set} (x : A) : A -> Set where\n  refl : x == x\n\
     K : {A : Set} (P : {x : A} -> x == x -> Set)\n\
     \x20 -> ((x : A) -> P {x} refl)\n\
     \x20 -> {x : A} (p : x == x) -> P p\n\
     K P h refl = h _\n";

/// **Soundness.**  `Solution` must not fire on `x =?= x`: that is upstream's
/// `Deletion`, which `--without-K` forbids.  Solving it would make `K`
/// derivable, and `basicUnifyStrategy`'s `i == j -> mzero` is the single line
/// that stops it.
#[test]
fn the_k_rule_is_refused_under_without_k() {
    let opts = crate::monad::options::PragmaOptions {
        without_k: true,
        ..Default::default()
    };
    let t = super::check_source_with_options(K_SRC, opts).expect("the fixture parses");
    assert!(t.units() > 0);
    assert!(t.ok() < t.units(), "WRONG ACCEPT of K under --without-K: {:?}", t.outcomes);
}

/// `--cubical-compatible` gates `Deletion` only through the `--without-K` it
/// implies (`setDefault`), so the collapsed `without_k` is what decides; the
/// driver sets it.  Here the record is built by hand with `without_k` *off*,
/// which is `--cubical-compatible --with-K`, and `agda` 2.9.0 accepts K there.
#[test]
fn cubical_compatible_with_k_performs_deletion() {
    let opts = crate::monad::options::PragmaOptions {
        cubical_compatible: true,
        without_k: false,
        ..Default::default()
    };
    let t = super::check_source_with_options(K_SRC, opts).expect("the fixture parses");
    assert_eq!(t.ok(), t.units(), "{:?}", t.outcomes);
}

/// Without `--without-K`, `agda` 2.9.0 has K: `Deletion` removes the
/// reflexive equation `x =?= x` and the clause checks.
#[test]
fn the_k_rule_is_performed_by_default() {
    expect_all_ok(K_SRC);
}

/// `Vec A (suc n)`: the index equation is `suc n' =?= suc n`, which
/// `Injectivity` decomposes to `n' =?= n` — and that is only solvable because
/// the decomposed equation carries a type (upstream's `getFullyAppliedConType`).
/// Accepted by real `agda` 2.9.0.
#[test]
fn a_successor_index_decomposes_and_then_solves() {
    expect_all_ok(
        "module M where\n\
         data N : Set where\n  zero : N\n  suc  : N -> N\n\
         data Vec (A : Set) : N -> Set where\n\
         \x20 nil  : Vec A zero\n\
         \x20 cons : {n : N} -> A -> Vec A n -> Vec A (suc n)\n\
         hd : {A : Set} (n : N) -> Vec A (suc n) -> A\n\
         hd n (cons x xs) = x\n",
    );
}

/// **Soundness.**  Giving `Injectivity`'s children a type also lets `Conflict`
/// fire on them, and `Conflict` is a *refutation*: in the coverage checker it
/// drops a constructor from the covering, so a wrong one turns a partial
/// function into a total one.  `g2` at `G n` with `n` flexible must be
/// *solved*, not refuted.
///
/// This driver checks signatures and clauses, not coverage, so the assertion
/// here is the clause-level half: the `g2` clause must check.  The coverage
/// half — that `part .zero g1 = true` alone is rejected as incomplete — is in
/// the accept/reject suite run against real `agda` 2.9.0, because only the
/// whole binary runs the coverage checker.
#[test]
fn a_flexible_index_does_not_refute_a_constructor() {
    expect_all_ok(
        "module M where\n\
         data N : Set where\n  zero : N\n  suc  : N -> N\n\
         data Bool : Set where\n  true : Bool\n  false : Bool\n\
         data G : N -> Set where\n  g1 : G zero\n  g2 : G (suc zero)\n\
         part : (n : N) -> G n -> Bool\n\
         part .zero g1 = true\n\
         part .(suc zero) g2 = false\n",
    );
}

/// `Solution` at an equation between two *different* flexible variables is the
/// `J` eliminator, which `--without-K` keeps.  Accepted by real `agda` 2.9.0
/// with and without the flag.
#[test]
fn the_j_eliminator_is_accepted() {
    expect_all_ok(
        "module M where\n\
         data _==_ {A : Set} (x : A) : A -> Set where\n  refl : x == x\n\
         J : {A : Set} (P : (x y : A) -> x == y -> Set)\n\
         \x20 -> ((x : A) -> P x x refl)\n\
         \x20 -> (x y : A) (p : x == y) -> P x y p\n\
         J P h x .x refl = h x\n",
    );
}

/// Matching an *indexed* type whose indices already agree needs no refinement
/// at all — the unifier is handed no equations it has to solve.
#[test]
fn an_indexed_match_whose_indices_already_agree_checks() {
    expect_all_ok(
        "module M where\n\
         data N : Set where\n  zero : N\n  suc  : N -> N\n\
         data Ix : N -> Set where\n  c : Ix zero\n\
         f : Ix zero -> N\n\
         f c = zero\n",
    );
}

/// And when they provably *disagree*, the clause is rejected — upstream's
/// `ImpossibleConstructor`.
#[test]
fn an_impossible_constructor_is_rejected() {
    expect_not_accepted(
        "module M where\n\
         data N : Set where\n  zero : N\n  suc  : N -> N\n\
         data Ix : N -> Set where\n  c : Ix zero\n  d : Ix (suc zero)\n\
         f : Ix zero -> N\n\
         f d = zero\n",
    );
}

/// A record pattern must raise `NotImplemented`, not fall through to something
/// that looks like success.
#[test]
fn a_record_pattern_does_not_check_clean() {
    let src = format!(
        "module M where\n{NAT}\
         record P : Set where\n  field\n    fst : N\n    snd : N\n\
         f : P -> N\n\
         f record {{ fst = a ; snd = b }} = a\n"
    );
    let t = check_source(&src).expect("the fixture parses and scope-checks");
    assert!(
        t.units() == 0 || t.ok() < t.units(),
        "an unported pattern form checked clean: {:?}",
        t.outcomes
    );
}

/// The left-hand side loop is a `loop`, and the pattern traversals are bounded
/// by the source text.  A deeply nested constructor pattern is the thing that
/// would blow a 2 MiB test-thread stack if any of them were recursive over a
/// normal form.
fn nested_pattern_source(depth: usize) -> String {
    let mut pat = String::from("zero");
    for _ in 0..depth {
        pat = format!("(suc {pat})");
    }
    format!("module M where\n{NAT}f : N -> N\nf {pat} = zero\nf _ = zero\n")
}

/// A nested pattern on the 2 MiB stack a Rust test thread gets.
///
/// **Measured finding, not a design claim**: at depth 60 the *front end*
/// overflows this stack before the elaborator is ever entered — `agda-syntax`'s
/// pattern tree is built and cloned recursively, several frames per level.  So
/// 40 is what this test can use, and the only thing it can assert on a small
/// stack is that the left-hand side checker does not make things *worse*.  The
/// real depth test is the next one.
#[test]
fn a_nested_pattern_checks_on_a_small_stack() {
    let src = nested_pattern_source(40);
    let t = check_source(&src).expect("the fixture parses and scope-checks");
    assert!(t.units() > 0);
    assert_eq!(t.ok(), t.units(), "outcomes = {:?}", t.outcomes);
}

/// The same, at a depth that needs a real stack.  Run on a thread with one, as
/// the corpus sweep does and for the same reason: what is being tested is that
/// nothing in the *elaborator* blows the stack on a deeply nested pattern, and
/// the front end's own recursion would otherwise mask that.
///
/// It is *quadratic* in the nesting, as upstream is: each split substitutes the
/// whole out-pattern list, which has one more node after every split.  400 runs
/// in about a second in a debug build; 1500 takes twenty.
#[test]
fn a_deeply_nested_pattern_terminates_given_a_real_stack() {
    let src = nested_pattern_source(400);
    let t = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || check_source(&src))
        .expect("spawn")
        .join()
        .expect("the nested-pattern probe")
        .expect("the fixture parses and scope-checks");
    assert!(t.units() > 0);
    assert_eq!(t.ok(), t.units(), "outcomes = {:?}", t.outcomes);
}

/// Several clauses of the same function, each with a different constructor, all
/// check independently: a failure to roll the split state back would show up
/// here as the second clause inheriting the first's telescope.
#[test]
fn clauses_do_not_leak_state_into_each_other() {
    let t = expect_all_ok(&format!(
        "module M where\n{NAT}{BOOL}\
         f : N -> Bool -> N\n\
         f zero    true  = zero\n\
         f zero    false = zero\n\
         f (suc n) true  = n\n\
         f (suc n) false = suc n\n"
    ));
    // 2 for `N` (signature + definition), 2 for `Bool`, 1 signature, 4 clauses.
    assert_eq!(t.units(), 2 + 2 + 1 + 4, "outcomes = {:?}", t.outcomes);
}

/* -------------------------------------------------------------------------- */
/* Parameterised data types                                                   */
/* -------------------------------------------------------------------------- */
//
// These only became reachable when `Rules/Data.hs` landed: before it, the
// driver registered a data type's *signature* as an axiom and nothing as a
// `Defn::Datatype`, so `isDataOrRecordType` found nothing to split on.

const LIST: &str = "data List (A : Set) : Set where\n  nil  : List A\n  cons : A -> List A -> List A\n";

#[test]
fn a_parameterised_data_type_can_be_split_on() {
    expect_all_ok(&format!(
        "module M where\n{BOOL}{LIST}\
         head0 : List Bool -> Bool\n\
         head0 nil          = true\n\
         head0 (cons x xs)  = x\n"
    ));
}

#[test]
fn the_parameters_of_a_constructor_pattern_are_not_pattern_variables() {
    // `nil`'s type is `(A : Set) -> List A`; the parameter is *applied*, not
    // matched, so the clause telescope must be empty and the right-hand side
    // must not be able to see an `A`.
    expect_all_ok(&format!(
        "module M where\n{BOOL}{LIST}\
         null : List Bool -> Bool\n\
         null nil         = true\n\
         null (cons _ _)  = false\n"
    ));
}

#[test]
fn a_nested_pattern_under_a_parameterised_constructor_checks() {
    expect_all_ok(&format!(
        "module M where\n{BOOL}{LIST}\
         second : List Bool -> Bool\n\
         second nil                 = true\n\
         second (cons _ nil)        = true\n\
         second (cons _ (cons y _)) = y\n"
    ));
}

/// The implicit parameter of a constructor whose data type has one is inserted,
/// not demanded of the user.
#[test]
fn implicit_constructor_parameters_are_inserted() {
    expect_all_ok(&format!(
        "module M where\n{BOOL}\
         data Box {{A : Set}} : Set where\n  box : A -> Box\n\
         unbox : Box {{Bool}} -> Bool\n\
         unbox (box b) = b\n"
    ));
}


/* -------------------------------------------------------------------------- */
/* A right-hand side that used to diverge                                     */
/* -------------------------------------------------------------------------- */

/// `~/agda/test/Succeed/Const.agda`, reduced.  This **used** not to terminate;
/// it now checks clean in under a second and the `#[ignore]` is gone.
///
/// ```text
/// const  : {A B : Set} → A → B → A
/// _<$>_  : {A B : Set} → (A → B) → F A → F B
/// _<*>_  : {A B : Set} → F (A → B) → F A → F B
/// test x y = (const <$> x) <*> y
/// ```
///
/// # What is, and is not, established about why
///
/// The old driver could not check this clause at all.  `bind_and_check` did not
/// look at a pattern's *hiding*: for `test {A} {B} x y`, the two hidden domains
/// made it insert two anonymous binders while keeping all four user patterns,
/// so it ran out of `Pi`s and returned
/// `NotImplemented("clause with more patterns than Pis")` in 362 µs.  With
/// `Rules/LHS.hs` the patterns are matched properly and the right-hand side is
/// reached — at which point `check_expr` did not return.
///
/// **Measured:** on the tree as of the
/// `MetaInstantiation::is_open`/`isOpenMeta` fix, this fixture terminates
/// *both* with and without that fix, so whatever unwedged it landed earlier.
/// Its three sibling reproducers —
/// `~/agda/test/Succeed/SameMeta.agda`,
/// `~/agda/test/Fail/PruningNonMillerPatternFail.agda` and
/// `~/agda/test/Fail/NotStronglyRigidOccurrence.agda` — do *not*: they time out
/// without the fix and finish in 0.01 s with it.  So this test is kept as a
/// cheap in-process guard, and
/// [`crate::monad::base::MetaInstantiation::is_open`] carries the account of
/// the awake-queue spin that those three exhibited.
#[test]
fn const_agda_checks_in_the_right_hand_side() {
    let src = "module M where\n\
         const : {A B : Set} -> A -> B -> A\n\
         const a b = a\n\
         postulate\n\
         \u{20}\u{20}F : Set -> Set\n\
         \u{20}\u{20}_<$>_ : {A B : Set} -> (A -> B) -> F A -> F B\n\
         \u{20}\u{20}_<*>_ : {A B : Set} -> F (A -> B) -> F A -> F B\n\
         test : {A B : Set} -> F A -> F B -> F A\n\
         test x y = (const <$> x) <*> y\n";
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            let _ = tx.send(check_source(src).map(|t| t.ok() == t.units()));
        })
        .expect("spawn");
    match rx.recv_timeout(std::time::Duration::from_secs(30)) {
        Ok(r) => assert!(matches!(&r, Ok(true)), "checked, but not cleanly: {r:?}"),
        Err(_) => panic!("the awake queue is spinning again; see the doc comment"),
    }
}
