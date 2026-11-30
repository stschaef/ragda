-- Twin of AccPruneReducesType where the dependency is real: `Phantom` is a
-- postulate, so `Phantom x` does not reduce, `x` cannot be pruned from `Y`,
-- and `Z y z == rigid (Y x y)` stays unsolved (agda: unsolved metas).
-- Killing a variable the type still mentions turns this into a WRONG-ACCEPT.
module RejPruneTypeNeedsVar where

open import Agda.Builtin.Equality

postulate
   A : Set
   Phantom : A → Set
   rigid : A → A
   inj : {x : A} → Phantom x → A

mutual
  X : A → A → A → A
  X = _

  Y : (x y : A) → Phantom x
  Y = _

  c₁ : (x y : A) → X x y y ≡ rigid y
  c₁ x y = refl

  c₂ : (x y z : A) → X x y z ≡ rigid (inj (Y x y))
  c₂ x y z =  refl
