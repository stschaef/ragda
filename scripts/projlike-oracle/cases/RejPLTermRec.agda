module RejPLTermRec where
open import Agda.Builtin.Nat

-- A projection-like function called on a recursive call's argument does not
-- make the argument structurally smaller: `pred'` is projection-like in its
-- `W A` argument and the termination checker must not see `pred' A w` as a
-- subterm of `w` (it only sees through constructors and proper projections).
record W (A : Set) : Set where
  inductive
  constructor wrap
  field unwrap : Nat

pred' : (A : Set) → W A → W A
pred' A w = w

loop : (A : Set) → W A → Nat
loop A w = loop A (pred' A w)
