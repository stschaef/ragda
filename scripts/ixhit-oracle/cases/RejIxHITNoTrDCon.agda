{-# OPTIONS --cubical --prop #-}
-- Without trD a transport of a constructor is stuck (its conComp is empty at an indexed family): it is not the constructor.
module RejIxHITNoTrDCon where
open import IxHITTransp
open import Agda.Builtin.Cubical.Sub renaming (primSubOut to outS)

data ⊤ₚ : Prop where
  ttₚ : ⊤ₚ

-- An index in Prop: defineTranspFun gives the family no transport function.
data T : ⊤ₚ → Set where
  c : T ttₚ
  l : c ≡ c

test : transp (λ i → T ttₚ) i0 c ≡ c
test = refl
