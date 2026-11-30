module AccDepField where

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

-- The type of `snd` is `F (self .fst)`; it is a function type only if `self`
-- is `r n`, so the pattern `m` after the projection needs the threaded self.
r : Nat → R
r n .fst = true
r n .snd m with m
r n .snd m | zero  = true
r n .snd m | suc _ = true

chk : T (r zero .snd (suc zero))
chk = tt
