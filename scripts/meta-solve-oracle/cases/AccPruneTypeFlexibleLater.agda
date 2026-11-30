-- Companion of AccPruneReducesType where `x` occurs in `Y`'s type under a
-- meta (`T x y`, still unsolved when `c₂` is checked).  forceNotFree reports
-- it MaybeFree (Flexible), so the prune of `Y` waits; `c₃` solves `T` with a
-- constant family, and the stuck `Z y z == rigid (Y x y)` is retried and
-- solved.  agda 2.9.0 accepts.
module AccPruneTypeFlexibleLater where

open import Agda.Builtin.Equality

postulate
   A : Set
   rigid : {B : Set} → B → A

mutual
  T : A → A → Set
  T = _

  X : A → A → A → A
  X = _

  Y : (x y : A) → T x y
  Y = _

  c₁ : (x y : A) → X x y y ≡ rigid y
  c₁ x y = refl

  c₂ : (x y z : A) → X x y z ≡ rigid (Y x y)
  c₂ x y z =  refl

  c₃ : T ≡ λ _ _ → A
  c₃ = refl
