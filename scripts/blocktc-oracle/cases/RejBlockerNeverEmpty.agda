module RejBlockerNeverEmpty where
open import BlockTCLib
-- blockerAny [] is neverUnblock: the constraint is never woken.
macro
  nev : Term → TC ⊤
  nev hole = blockTC (blockerAny [])

t : Nat
t = nev
