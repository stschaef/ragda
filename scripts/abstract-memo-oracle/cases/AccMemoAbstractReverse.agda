-- whnf memo vs abstract mode, the other way: `f` met stuck outside the
-- block must still reduce inside a later abstract block.
module AccMemoAbstractReverse where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

abstract
  f : Nat
  f = 3

g : Nat → Nat
g x = x

h : g f ≡ f
h = refl

abstract
  p : f ≡ 3
  p = refl

  p′ : g f ≡ 3
  p′ = refl
