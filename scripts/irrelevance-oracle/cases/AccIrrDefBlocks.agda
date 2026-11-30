module AccIrrDefBlocks where
open import Agda.Builtin.Nat
ap : (Nat → Nat) → Nat → Nat
ap f x = f x
postulate .a : Nat
abstract
  .b : Nat
  b = a
private
  .c : Nat
  c = b
instance
  .i : Nat
  i = a
