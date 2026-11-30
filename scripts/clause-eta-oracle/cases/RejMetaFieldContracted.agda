-- The twin of AccMetaFieldContracted: upstream stores the field contracted
-- to `B .+`, so `normalise` IS headed by `BStr._+_` and this is false.
module RejMetaFieldContracted where

open import EtaCommon

conv : {A : Set} → BStr A → RStr A
RStr._+_ (conv B) = _
RStr.isR (conv B) = BStr.isR B

module _ {A : Set} (b : BStr A) where
  t : headIsPlus (RStr._+_ (conv b)) ≡ false
  t = refl
