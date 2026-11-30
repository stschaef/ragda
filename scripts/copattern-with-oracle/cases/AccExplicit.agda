module AccExplicit where

data Bool : Set where
  true false : Bool

record Unit : Set where
  constructor tt

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record R : Set where
  field
    fst : Bool
    snd : Bool
open R

-- The with-clauses spell the parent's projection out; both fields have the
-- same type, so naming the other one would still be well-typed.
f : Nat → R
f n .fst with n
f n .fst | zero  = true
f n .fst | suc _ = true
f n .snd = false

chk : T (f (suc zero) .fst)
chk = tt
