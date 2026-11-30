module RejDataGenTwoPositionalSwapped where

open import Agda.Primitive
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat

private
  variable
    ℓ ℓ' : Level
    A : Set ℓ
    B : Set ℓ'

data P (f : A → B) : Set where
  p : P f

t : Set
t = P {lzero} {Nat} {lzero} {⊤} (λ _ → zero)
