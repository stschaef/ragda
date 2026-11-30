-- Twin of AccDottedConApp: the distributed lazy constructor `.c1` is not
-- forced by anything, so it may not stand for a case split
-- ([ForcedConstructorNotInstantiated]); accepting it would make `f` miss
-- the `c2` case.
module RejDottedConAppNotForced where
open import Agda.Builtin.Nat

data D : Set where
  c1 : Nat → Nat → D
  c2 : Nat → Nat → D

f : D → Nat
f (.(c1 n) m) = n
