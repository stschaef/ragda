-- whnf memo vs abstract mode: `f` reduced inside the abstract block must
-- not be served back reduced outside it.
module RejMemoAbstractSeq where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

abstract
  f : Nat
  f = 3

  p : f ≡ 3
  p = refl

q : f ≡ 3
q = refl
