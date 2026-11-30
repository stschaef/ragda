module AccInstances where

open import Smoke.Base
open import Smoke.Instances

_ : sum (1 ∷ 2 ∷ 3 ∷ []) ≡ 6
_ = refl

_ : total ≡ (6 , 1 ∷ 2 ∷ 3 ∷ [])
_ = refl

_ : pred² 3 ≡ just (2 , 1)
_ = refl

_ : pred² 1 ≡ nothing
_ = refl

_ : (just 1 <> nothing <> just 2) ≡ just 3
_ = refl

_ : (1+_ <$> (1 ∷ 2 ∷ [])) ≡ 2 ∷ 3 ∷ []
_ = refl

p q : Maybe (ℕ × List ℕ)
p = just (1 , 2 ∷ [])
q = just (3 , 4 ∷ [])

_ : (p <> nothing <> q) ≡ just (4 , 2 ∷ 4 ∷ [])
_ = refl

_ : mconcat ((p ∷ []) ∷ (nothing ∷ q ∷ []) ∷ []) ≡ p ∷ nothing ∷ q ∷ []
_ = refl
