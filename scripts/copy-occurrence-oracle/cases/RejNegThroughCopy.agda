-- A negative occurrence through a module-application copy, in a mutual
-- function body, is still negative.
module RejNegThroughCopy where

data ⊥ : Set where

module M (Key : Set) where
  data Neg (A : Set) : Set where
    c : (A → ⊥) → Neg A

module U (Key : Set) where
  module N = M Key

  data Bad : Set
  Bads : Set

  data Bad where
    b : Bads → Bad

  Bads = N.Neg Bad
