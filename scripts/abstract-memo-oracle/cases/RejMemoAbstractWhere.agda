-- whnf memo vs abstract mode, within one declaration: the `where` block's
-- abstract `r` reduces `f`, then `q`'s concrete right-hand side needs it.
module RejMemoAbstractWhere where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

abstract
  f : Nat
  f = 3

q : f ≡ 3
q = refl
  where
  abstract
    r : f ≡ 3
    r = refl
