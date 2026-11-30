module AccSectionGenBodyUsesVar where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

private
  variable
    ℓ ℓ' : Level
    A : Set ℓ
    B : Set ℓ'

module M (x : A) where
  const : B → A
  const _ = x

t : M.const 3 true ≡ 3
t = refl
