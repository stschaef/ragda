module AccSectionGenParam where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

private
  variable
    ℓ ℓ' : Level
    A : Set ℓ
    B : Set ℓ'

module _ (f : A → B) where
  app : A → B
  app x = f x

  idA : A → A
  idA x = x

app' : {ℓ : Level} {A : Set ℓ} {ℓ' : Level} {B : Set ℓ'} (f : A → B) → A → B
app' = app

t : app suc 1 ≡ 2
t = refl
