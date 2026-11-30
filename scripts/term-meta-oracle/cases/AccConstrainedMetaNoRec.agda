{-# OPTIONS --allow-unsolved-metas #-}
-- `test`'s meta `_k` is open and was constrained (by the postponed
-- `if _b then _k else 0 = 0`, solved once `_b := false`), and elsewhere a
-- solved instance (`cI {_n}`) reaches an open meta, so the older
-- `OpenMetaGate` (G4) refuses it.  The source of `test`'s block names no
-- member, so no solution agda can give `_k` makes `test` recursive.
module AccConstrainedMetaNoRec where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
postulate
  C : Set
  instance cI : {n : Nat} → C
use : ⦃ C ⦄ → Nat
use = 0
x : Nat
x = use
if_then_else_ : Bool → Nat → Nat → Nat
if true then a else b = a
if false then a else b = b
g : {b : Bool} {k : Nat} → (if b then k else 0) ≡ 0 → b ≡ false → Nat
g _ _ = 0
test : Nat → Nat
test n = g refl refl
