module AccModuleTelPattern where

open import WLBase

-- A pattern in a module telescope binds its variables as lets
-- (addTypedPatterns); a with-clause in the module reads them.
module M (n : Nat) ((a , b) : Nat × Nat) (k : Nat) where
  v : Nat → Nat
  v m with zero
  ... | zero  = b
  ... | suc x = a

v-ok : (n : Nat) (p : Nat × Nat) (k m : Nat) → M.v n p k m ≡ snd p
v-ok n p k m = refl
