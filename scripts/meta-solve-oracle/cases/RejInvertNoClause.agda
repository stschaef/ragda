-- No clause of `F` has the head `Bool`, so `F X = Bool` is a definite
-- mismatch (`invertFunction`'s `err`): agda rejects with UnequalTerms.
module RejInvertNoClause where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data Unit : Set where
  unit : Unit

F : Nat → Set
F zero    = Nat
F (suc n) = Unit

mutual
  X : Nat
  X = _

  test : F X ≡ Bool
  test = refl
