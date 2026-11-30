module AccFunctor where

open import Smoke.Base
open import Smoke.Category
open import Smoke.Functor

F : Functor (Sets 0ℓ) (Sets 0ℓ)
F = MaybeF ∘F idF ∘F MaybeF

_ : Functor.F₁ F 1+_ (just (just 1)) ≡ just (just 2)
_ = refl

_ : Functor.F₀ F ℕ ≡ Maybe (Maybe ℕ)
_ = refl

_ : Functor.F₁ F 1+_ (just nothing) ≡ just nothing
_ = Functor.identity F (just nothing)
