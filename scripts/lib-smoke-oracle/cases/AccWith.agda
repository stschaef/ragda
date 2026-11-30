module AccWith where

open import Smoke.Base
open import Smoke.With

_ : sort (3 ∷ 1 ∷ 2 ∷ 1 ∷ []) ≡ 1 ∷ 1 ∷ 2 ∷ 3 ∷ []
_ = refl

_ : filter (2 ≤?_) (3 ∷ 1 ∷ 2 ∷ []) ≡ 3 ∷ 2 ∷ []
_ = refl

_ : both (5 ∷ 6 ∷ 7 ∷ []) 0 2 ≡ just (5 , 7)
_ = refl

_ : both (5 ∷ 6 ∷ 7 ∷ []) 0 3 ≡ nothing
_ = refl

_ : sum-diff (2 , 3) ≡ 5
_ = refl

_ : uncurry′ _+ℕ_ (2 , 3) ≡ 5
_ = refl

_ : 2 +ℕ 3 ≡ 3 +ℕ 2
_ = swap-sum (2 , 3)
