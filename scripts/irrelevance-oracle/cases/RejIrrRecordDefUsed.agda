module RejIrrRecordDefUsed where
open import Agda.Builtin.Nat
ap : (Nat → Nat) → Nat → Nat
ap f x = f x
record R : Set where
  field n : Nat
  .m : Nat
  m = n
open R
k : R → Nat
k r = m r
