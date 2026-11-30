-- Matching `refl : n ≡ zero` refines the module parameter `n` to `zero`
-- inside the clause (checkLeftHandSide's cxt/paramSub, Rules/LHS.hs:726-827),
-- so `T n` reduces to `Unit` on the right-hand side.  The module is then
-- applied from outside at `zero`.
module AccRefineParam where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data _≡_ {A : Set} (x : A) : A -> Set where
  refl : x ≡ x

data Unit : Set where
  tt : Unit

data Empty : Set where

T : Nat -> Set
T zero    = Unit
T (suc _) = Empty

module M (n : Nat) where
  f : n ≡ zero -> T n
  f refl = tt

use : T zero
use = M.f zero refl
