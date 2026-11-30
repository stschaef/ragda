-- RejPropEqSubst with a Prop-valued motive: allowed.
{-# OPTIONS --prop #-}
module AccPropEqSubstProp where

data _≡ₚ_ {A : Set} (x : A) : A → Prop where
  refl : x ≡ₚ x

substₚ : {A : Set} (B : A → Prop) {x y : A} → x ≡ₚ y → B x → B y
substₚ B refl bx = bx
