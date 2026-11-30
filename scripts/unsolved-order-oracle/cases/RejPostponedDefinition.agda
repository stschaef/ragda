module RejPostponedDefinition where
-- Fail/FrozenMVar2's shape: the module application leaves the level of
-- `Assoc`'s result open (frozen), so `f`'s clauses cannot be checked and
-- its definition stays a CheckFunDef constraint; agda reports it as
-- [UnsolvedConstraints].
open import Agda.Primitive
open import Agda.Builtin.Equality

Rel : ∀ {a} → Set a → (ℓ : Level) → Set (a ⊔ lsuc ℓ)
Rel A ℓ = A → A → Set ℓ

module Props {a ℓ} {A : Set a} (_≈_ : Rel A ℓ) where
  Idem : (A → A) → Set _
  Idem f = ∀ x → f (f x) ≈ f x

open Props _≡_

data N : Set where
  z : N
  s : N → N

id : N → N
id n = n

f : Idem id
f z = refl
f (s n) = refl
