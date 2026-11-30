-- `λ x y → b .+ y x` is not an eta-redex: contracting it would be wrong.
module RejFlippedNotContracted where

open import EtaCommon

flipped : {A : Set} → BStr A → A → A → A
flipped B = λ x y → BStr._+_ B y x

module _ {A : Set} (b : BStr A) where
  t : headIsPlus (flipped b) ≡ true
  t = refl
