-- whnf memo vs abstract mode inside one mutual block: the abstract body
-- reduces `f`, the concrete body after it must not see the reduct.
module RejMemoAbstractMutual where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

abstract
  f : Nat
  f = 3

mutual
  abstract
    p : f ≡ 3
    p = refl

  q : f ≡ 3
  q = refl
