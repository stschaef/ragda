module AccGeneralize where

open import Smoke.Base hiding ([]; _∷_)
open import Smoke.Generalize

_ : map 1+_ three′ ++ [] ≡ 8 ∷ 8 ∷ 8 ∷ []
_ = refl

_ : Sized.size (sized (three′ ++ three′)) ≡ 6
_ = refl

_ : zipWith _+ℕ_ three′ (1 ∷ 2 ∷ 3 ∷ []) ≡ 8 ∷ 9 ∷ 10 ∷ []
_ = refl

_ : map (λ x → x) (replicate {n = 2} true) ≡ true ∷ true ∷ []
_ = map-id
