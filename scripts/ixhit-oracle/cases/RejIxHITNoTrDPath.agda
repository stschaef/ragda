{-# OPTIONS --cubical --prop #-}
-- As RejIxHITNoTrDCon for the path constructor.
module RejIxHITNoTrDPath where
open import IxHITTransp
open import Agda.Builtin.Cubical.Sub renaming (primSubOut to outS)

data ⊤ₚ : Prop where
  ttₚ : ⊤ₚ

-- An index in Prop: defineTranspFun gives the family no transport function.
data T : ⊤ₚ → Set where
  c : T ttₚ
  l : c ≡ c

test : (j : I) → transp (λ i → T ttₚ) i0 (l j) ≡ l j
test j = refl
