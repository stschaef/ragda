module RejModuleTelPattern where

open import WLBase

module M (n : Nat) ((a , b) : Nat × Nat) (k : Nat) where
  v : Nat → Nat
  v m with zero
  ... | zero  = b
  ... | suc x = a

-- `b` is the second component of the pair, not a neighbouring parameter.
bad : (n : Nat) (p : Nat × Nat) (k m : Nat) → M.v n p k m ≡ fst p
bad n p k m = refl
