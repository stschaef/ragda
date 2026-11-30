-- ragda-error: SplitInProp
-- An indexed proposition eliminated into Set (Fail/Prop-EqNoEliminator's
-- shape): the target `B y` is a Set.
{-# OPTIONS --prop #-}
module RejPropEqSubst where

data _≡ₚ_ {A : Set} (x : A) : A → Prop where
  refl : x ≡ₚ x

subst : {A : Set} (B : A → Set) {x y : A} → x ≡ₚ y → B x → B y
subst B refl bx = bx
