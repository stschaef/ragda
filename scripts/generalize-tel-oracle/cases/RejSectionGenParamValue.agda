module RejSectionGenParamValue where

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

t : app suc 1 ≡ 1
t = refl
