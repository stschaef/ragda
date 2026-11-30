module RejDataGenParamPositionalSwapped where

open import Agda.Primitive
open import Agda.Builtin.Unit

private
  variable
    ℓ : Level

data D {C : Set ℓ} (f : C → C) : Set ℓ where
  c : C → D f

t : Set
t = D {⊤} {lzero} (λ x → x)
