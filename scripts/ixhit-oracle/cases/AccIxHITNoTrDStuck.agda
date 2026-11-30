{-# OPTIONS --cubical --prop #-}
-- The stuck transport is equal to itself, and i1 is still the identity.
module AccIxHITNoTrDStuck where
open import IxHITTransp
open import Agda.Builtin.Cubical.Sub renaming (primSubOut to outS)

data ⊤ₚ : Prop where
  ttₚ : ⊤ₚ

-- An index in Prop: defineTranspFun gives the family no transport function.
data T : ⊤ₚ → Set where
  c : T ttₚ
  l : c ≡ c

test : (j : I) → transp (λ i → T ttₚ) i1 (l j) ≡ l j
test j = refl
