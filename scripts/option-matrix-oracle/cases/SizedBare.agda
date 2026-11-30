module SizedBare where

open import Agda.Builtin.Size

data Nat {i : Size} : Set where
  zero : Nat {i}
  suc  : {j : Size< i} → Nat {j} → Nat {i}
