-- whnf memo vs abstract mode in a pass that switches mode per definition
-- (positivity, inConcreteOrAbstractMode): the abstract `F` must stay
-- opaque to the concrete data type's check.
module RejMemoAbstractPositivity where

open import Agda.Builtin.Nat

abstract
  F : Set → Set
  F X = Nat

mutual
  abstract
    G : Set → Set
    G X = F X

  data D : Set where
    c : (F D → D) → D
