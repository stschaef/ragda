{-# OPTIONS --allow-unsolved-metas #-}
module RejGenSortMetaUsedIllTyped where

variable
  A : _

id : A → A
id x = x

data Nat : Set where
  zero : Nat

data Bool : Set where
  true : Bool

-- The warning excuses nothing later in the file.
t : Bool
t = id zero
