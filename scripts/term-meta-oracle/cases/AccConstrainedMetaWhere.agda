{-# OPTIONS --allow-unsolved-metas #-}
-- AccConstrainedMetaNoRec, where the source names a member (`aux`): the open
-- meta is read as mentioning `aux`, and the block is still acyclic.
module AccConstrainedMetaWhere where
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
test n = g refl refl + aux
  where
  aux : Nat
  aux = n
