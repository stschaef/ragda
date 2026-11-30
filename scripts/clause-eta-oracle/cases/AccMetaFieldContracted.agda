-- A copattern field left as `_` is solved through `equalFun`'s
-- eta-expanded comparison to `λ x y → B .+ x y`; the stored clause is
-- `instantiateFull`ed, whose `etaOnce` contracts it to `B .+`, and that is
-- what `normalise` returns.  (`Cubical.Algebra.BooleanRing.Base`'s
-- `BooleanRingStr→CommRingStr`, read by `solve!`'s `findRingNames`.)
module AccMetaFieldContracted where

open import EtaCommon

conv : {A : Set} → BStr A → RStr A
RStr._+_ (conv B) = _
RStr.isR (conv B) = BStr.isR B

module _ {A : Set} (b : BStr A) where
  t : headIsPlus (RStr._+_ (conv b)) ≡ true
  t = refl
