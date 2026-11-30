module RejPruneUnderBinderWrongVar where
open import Agda.Primitive
open import Agda.Builtin.Equality

private
  variable
    ℓ : Level
    A : Set ℓ

P : (x : A) → _
P x = x ≡ x

Q : {ℓ : Level} {A : Set ℓ} (x y : A) → P x ≡ (y ≡ y)
Q x y = refl
