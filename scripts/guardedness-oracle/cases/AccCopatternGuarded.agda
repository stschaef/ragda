-- The headline accepting case: a productive corecursive definition by
-- copatterns, which passes ONLY because `--guardedness` lets the (0,0) corner
-- of the call matrix count as evidence.
--
-- `tl (repeat n) = repeat n` gives `projsCaller = 1` (the coinductive `tl` on
-- the left), `projsCallee = 0`, hence `decr True 1 = Decr 1` in the corner and
-- nothing on the diagonal.  `terminationCounterexample` splits that corner off
-- the diagonal and only looks at it when `guardednessOption` is on.
--
-- Its twin is `RejCopatternNoGuardedness`, the same file with
-- `--no-guardedness`.  Read the two together: a port that ignores the flag
-- passes one of them and fails the other whichever way it is wrong.
--
-- # A standing OVER-REJECT — but no longer the LHS's, and no longer silent
--
-- This row used to be exit 86 with
--
--     unimplemented: left-hand side pattern that eliminates a non-function
--     type
--
-- because `rules::lhs` refused every copattern projection, so no file in this
-- port reached the termination checker by that route at all.  **That gap is
-- closed** (`Rules/LHS`'s `splitRest` and `Coverage`'s `splitResultRecord` are
-- ported), and the three `Rej` twins that used to stop at the same gate —
-- `RejCopatternNoGuardedness`, `RejUnguardedCorecursion`,
-- `RejInductiveProjectionGuard` — now reach a real exit 42 with
-- `[TerminationIssue]`.
--
-- What this row now reports is
--
--     the post-pass audit could not discharge Termination.TermCheck:
--     the call graph has a cycle (Stream -> Stream)
--
-- and the words before it are the point: *"1 declaration(s) checked and
-- nothing objected"*.  **The termination checker granted guardedness by the
-- copattern route.**  `check_termination` returned `Terminates` for `repeat`,
-- where its `--no-guardedness` twin returns `[TerminationIssue]` — which is
-- the accepting half of `--guardedness`, verified end to end, for the first
-- time.
--
-- The refusal is `agda-cli::typecheck`'s `termination_ran`, which requires
-- `recTerminates == Some(true)` of every record in the signature and falls
-- back to `acyclic` when it does not get it.  `Stream` is a *recursive*
-- coinductive record, so `termRecTel` gives the `Stream → Stream` call an `Le`
-- diagonal and `recTerminates` is `Just False` — upstream's value too, which
-- upstream exempts ("Records need not terminate, so we just put the error on
-- the debug log").  That line is the same one `term-mask-oracle.sh`'s
-- `AccRecordTelCycle` names, and its comment records that relaxing it takes
-- `test/Fail`'s exit-0 row from 1 to 4.  Closing this row means closing the
-- positivity and eta gaps that measurement exposed, not touching the LHS or
-- the termination checker.
{-# OPTIONS --guardedness #-}
module AccCopatternGuarded where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record Stream (A : Set) : Set where
  coinductive
  field
    hd : A
    tl : Stream A
open Stream

repeat : Nat → Stream Nat
hd (repeat n) = n
tl (repeat n) = repeat n
