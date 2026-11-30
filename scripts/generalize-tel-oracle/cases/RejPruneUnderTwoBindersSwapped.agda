module RejPruneUnderTwoBindersSwapped where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

private
  variable
    ℓ : Level
    A : Set ℓ

P : (x y : A) → _
P x y = x ≡ y

Q : {ℓ : Level} {A : Set ℓ} (x y : A) → P x y ≡ (y ≡ x)
Q x y = refl
