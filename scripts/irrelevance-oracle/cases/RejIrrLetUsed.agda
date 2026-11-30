module RejIrrLetUsed where
open import Agda.Builtin.Nat
ap : (Nat → Nat) → Nat → Nat
ap f x = f x
postulate .a : Nat
f : Nat
f = let .x : Nat
        x = a
    in x
