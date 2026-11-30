{-# OPTIONS --cubical #-}
module AccPiSortWeaklyRigid where

open import Agda.Primitive
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- Splitting `n` checks that every later telescope entry is cofibrant
-- (checkSortOfSplitVar, Rules/LHS.hs).  `P`'s type has sort
-- `PiSort Nat (λ i → Set (lsuc (ℓ i)))`, a weakly rigid dependency (under the
-- variable `ℓ`), which the reducer's forceNoAbsSort + piSortAbs
-- CodomainNormalised (Reduce.hs:466) makes `Setω`: fibrant.
f : (n : Nat) {ℓ : Nat → Level} (P : (i : Nat) → Set (ℓ i)) → Nat
f zero    P = 0
f (suc n) P = 1

_ : f 3 (λ _ → Nat) ≡ 1
_ = refl
