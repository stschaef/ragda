module AccConSelf where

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

F : Bool → Set
F true  = Nat → Bool
F false = Bool

record R : Set where
  field
    fst : Bool
    snd : F fst
open R

-- Issue #1546: under a constructor pattern `self` is abstracted over the
-- constructor's arguments; `F (r (suc k) .fst)` must reduce to a pi.
r : Nat → R
r zero    .fst = false
r (suc k) .fst = true
r zero    .snd = true
r (suc k) .snd m with m
r (suc k) .snd m | zero  = true
r (suc k) .snd m | suc _ = true

chk : T (r (suc zero) .snd zero)
chk = tt
