{-# OPTIONS --cubical --no-import-sorts -WnoUnsupportedIndexedMatch #-}
module AccLambdaAwakeCubical where

open import Agda.Primitive renaming (Set to Type)
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path

refl : ∀ {ℓ} {A : Type ℓ} {x : A} → x ≡ x
refl {x = x} = λ _ → x

_×_ : ∀ {ℓ ℓ'} → Type ℓ → Type ℓ' → Type (ℓ ⊔ ℓ')
A × B = Σ A (λ _ → B)

record Iso {ℓ ℓ'} (A : Type ℓ) (B : Type ℓ') : Type (ℓ ⊔ ℓ') where
  constructor iso
  field
    fun : A → B
    inv : B → A
    sec : ∀ b → fun (inv b) ≡ b
    ret : ∀ a → inv (fun a) ≡ a

postulate
  isEquiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} → (A → B) → Type (ℓ ⊔ ℓ')
_≃_ : ∀ {ℓ ℓ'} → Type ℓ → Type ℓ' → Type (ℓ ⊔ ℓ')
A ≃ B = Σ (A → B) λ f → isEquiv f

postulate isoToEquiv : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} → Iso A B → A ≃ B

data V : (n : ℕ) → Type where
  [] : V zero
  _∷_ : ∀ {n} → ℕ → V n → V (suc n)

sucEquiv : ∀ {n} → (ℕ × V n) ≃ V (suc n)
sucEquiv = isoToEquiv (iso (λ (e , c) → e ∷ c)
                           (λ { (e ∷ c) → (e , c) })
                           (λ { (e ∷ c) → refl })
                           (λ (e , c) → refl))
