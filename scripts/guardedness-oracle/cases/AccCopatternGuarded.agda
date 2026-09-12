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
-- # A standing OVER-REJECT, for a reason outside the termination checker
--
-- This row is exit 86 here and 0 under `agda`, and it is *not* the
-- guardedness machinery that refuses it:
--
--     unimplemented: left-hand side pattern that eliminates a non-function
--     type
--
-- `rules::lhs` does not accept a copattern projection on the left, so no file
-- in this port reaches the termination checker by that route at all.  The row
-- is kept because it is the only end-to-end witness of the *accepting* half
-- of `--guardedness` and it will start doing that job when the LHS gap
-- closes; its `Rej` twins (`RejCopatternNoGuardedness`,
-- `RejUnguardedCorecursion`, `RejInductiveProjectionGuard`) stop at the same
-- gate and are carried for the same reason.  The rows that carry the evidence
-- today are `AccStructuralGuardedness` (the flag no longer refuses) and the
-- four `Rej*` rows that reach a real exit 42.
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
