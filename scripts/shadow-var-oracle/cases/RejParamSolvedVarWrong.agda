-- Twin of AccParamSolvedVar: `w` names the parameter `x` (3), not its
-- neighbour `k` (7).  Accepting this means `w` resolved to the wrong binder.
module RejParamSolvedVarWrong where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data Id {A : Set} : A → A → Set where
  refl : (x : A) → Id x x

module M (k : Nat) (x : Nat) where
  a : (y : Nat) (p : Id x y) → Nat
  a z (refl w) = w

test : M.a 7 3 3 (refl 3) ≡ 7
test = refl
