module RejFunctorMissingLaw where

open import Smoke.Base
open import Smoke.Category
open import Smoke.Functor

F : Functor (Sets 0ℓ) (Sets 0ℓ)
F = MaybeF ∘F idF ∘F MaybeF

-- `homomorphism` is missing and cannot be inferred.
G : Functor (Sets 0ℓ) (Sets 0ℓ)
G = record
  { F₀       = λ A → A
  ; F₁       = λ f x → f (f x)
  ; identity = λ _ → refl
  ; F-resp-≈ = λ {_} {_} {f} {g} p x → trans (cong f (p x)) (p (g x))
  }
