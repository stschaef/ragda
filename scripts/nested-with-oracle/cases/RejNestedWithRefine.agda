-- AccNestedWithRefine's must-fail twin: the module parameter is refined to
-- `suc zero` inside `g`'s clause only; the claim that `g` returns `zero`
-- on the `true` branch is false.
module RejNestedWithRefine where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A -> Set where
  refl : x ≡ x

module M (n : Nat) where
  g : n ≡ suc zero -> Bool -> Nat
  g refl b with b
  ... | false = n
  ... | true with n
  ...   | m = m

check : M.g (suc zero) refl true ≡ zero
check = refl
