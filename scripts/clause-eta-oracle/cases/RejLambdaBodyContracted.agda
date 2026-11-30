-- The twin of AccLambdaBodyContracted: the stored body is `B .+`, so
-- claiming `normalise (h b)` is not headed by `BStr._+_` is false.
module RejLambdaBodyContracted where

open import EtaCommon

h : {A : Set} → BStr A → A → A → A
h B = λ x y → BStr._+_ B x y

module _ {A : Set} (b : BStr A) where
  t : headIsPlus (h b) ≡ false
  t = refl
