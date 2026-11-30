module RejWithNoEquation where

open import Smoke.Base
open import Smoke.With

-- The with-abstracted `p x` is not rewritten without the `in` equation.
filter-idem′ : {A : Set} (p : A → Bool) (xs : List A) → filter p (filter p xs) ≡ filter p xs
filter-idem′ p []       = refl
filter-idem′ p (x ∷ xs) with p x
... | false = filter-idem′ p xs
... | true  = cong (x ∷_) (filter-idem′ p xs)
