-- The applied module parameters are dropped from the copy's occurrences, not
-- shifted onto the next argument: the copy of Neg A is still negative in A
-- even though M's parameters are unused.
module RejUnusedParamCopy where

data ⊥ : Set where

module M (Unused : Set) (B : Set) where
  data Neg (A : Set) : Set where
    c : (A → ⊥) → Neg A

module N = M ⊥ ⊥

data Bad : Set
Bads : Set

data Bad where
  b : Bads → Bad

Bads = N.Neg Bad
