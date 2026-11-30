-- The Pi that forcePiUsingInjectivity exposes is hidden and the argument is
-- visible: upstream inserts no implicit after forcing, so this is
-- `wrongPi` (WrongHidingInApplication), not an inserted {x} (which eta
-- would solve: ⊤ is a singleton).
module RejForcePiWrongHiding where

open import Agda.Builtin.Nat
open import Agda.Builtin.Unit

H : Nat → Set
H zero    = Nat
H (suc n) = {x : ⊤} → Nat → H n

g : (n : Nat) → H n
g zero    = 0
g (suc n) {x} y = g n

t : Nat
t = g _ 1
