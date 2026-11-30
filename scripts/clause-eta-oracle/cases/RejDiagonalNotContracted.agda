-- `λ x y → b .+ x x` is not an eta-redex (`isVar0` fails on the inner
-- lambda): contracting it to `b .+` would identify it with `_+_`.
module RejDiagonalNotContracted where

open import EtaCommon

diag : {A : Set} → BStr A → A → A → A
diag B = λ x y → BStr._+_ B x x

module _ {A : Set} (b : BStr A) where
  t : headIsPlus (diag b) ≡ true
  t = refl
