-- test/Succeed/Issue4005, renamed.  Pruning through `killed_type` built a
-- `NoAbs` codomain without strengthening it, and `lookupS` panicked (exit
-- 134).  Still 86 here (an abstract signature leaves metas open), and that is
-- what the KNOWN_OVER_REJECT entry pins: it must not be 134 again.
module AccPruneNoAbsStrengthen where

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Sigma using (Σ; _,_)

postulate
  F    : Set → Set₁
  P    : (A : Set) → F A → Set
  easy : {A : Set₁} → A

A : Set₁
A = Σ Set λ B → Σ (F B) (P B)

f : (X Y : A) → X ≡ Y
f (C , x , p) (D , y , q) = proof
  module _ where
  abstract

    proof : (C , x , p) ≡ (D , y , q)
    proof = easy
