module RejWrongProj where

data Bool : Set where
  true false : Bool

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record R : Set where
  field
    fst : Bool
    snd : Bool
open R

-- Twin of AccExplicit: a with-clause names `snd` under a `fst` parent.
-- Same field type, so only the projection comparison rejects it.
f : Nat → R
f n .fst with n
f n .fst | zero  = true
f n .snd | suc _ = true
f n .snd = false
