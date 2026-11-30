{-# OPTIONS --cubical --prop #-}
-- Without trD a transport of an hcomp still goes inside (compData, Primitive/Cubical.hs:702).
module AccIxHITNoTrDHComp where
open import IxHITTransp
open import Agda.Builtin.Cubical.Sub renaming (primSubOut to outS)

data ⊤ₚ : Prop where
  ttₚ : ⊤ₚ

-- An index in Prop: defineTranspFun gives the family no transport function.
data T : ⊤ₚ → Set where
  c : T ttₚ
  l : c ≡ c

test : (φ : I) (v : I → Partial φ (T ttₚ)) (v0 : Sub (T ttₚ) φ (v i0)) → transp (λ i → T ttₚ) i0 (hcomp v (outS v0)) ≡ hcomp (λ j o → transp (λ i → T ttₚ) i0 (v j o)) (transp (λ i → T ttₚ) i0 (outS v0))
test φ v v0 = refl
