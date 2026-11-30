-- ragda-error: UnequalTypes
-- AccVarCopy with the copy at Bool: N.x : Bool, which Q does not take.
module RejVarCopyWrongType where

data Nat : Set where
  zero : Nat

data Bool : Set where
  true : Bool

module M (A : Set) where
  variable
    x : A

module N = M Bool
open N

postulate
  Q : Nat → Set
  q : Q x
