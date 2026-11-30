module RejIrrExtLamParam where
open import Agda.Builtin.Nat
ap : (Nat → Nat) → Nat → Nat
ap f x = f x
module _ .(n : Nat) where
  .f : Nat → Nat
  f = λ { zero → n ; (suc m) → m }
