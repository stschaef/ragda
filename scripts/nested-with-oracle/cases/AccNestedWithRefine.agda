-- Nested withs in a clause that refines a module parameter (the shape of
-- upstream's Succeed/RefineParam): the clause is checked flattened, its
-- with-functions take the module parameter as `npars` (With.hs:378), and the
-- nested with inherits stripped patterns through `updateRHS`.
module AccNestedWithRefine where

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

check : M.g (suc zero) refl true ≡ suc zero
check = refl
