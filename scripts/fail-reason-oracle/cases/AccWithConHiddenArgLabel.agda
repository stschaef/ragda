-- A data constructor's named hidden argument, repeated in a with-clause.
module AccWithConHiddenArgLabel where

open import Agda.Builtin.Nat

data D : Set where
  c : {len : Nat} → Nat → D

postulate
  P : Nat → Set
  mk : (n : Nat) → P n

f : D → (k : Nat) → P k
f (c {len = m} v) k
  with k
f (c {len = m} v) k | j = mk j
