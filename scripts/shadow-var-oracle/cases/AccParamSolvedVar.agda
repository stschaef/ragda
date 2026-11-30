-- A pattern variable that unification solves to a module parameter
-- (`w := x`) is bound on the right-hand side to that parameter
-- (Rules/LHS/Problem.hs:329-330 + 359-380: upstream names the parameter's
-- slot `w`).  TypeTopology MGS.hlevels' `a x (refl x)`.
module AccParamSolvedVar where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data Id {A : Set} : A → A → Set where
  refl : (x : A) → Id x x

module M (k : Nat) (x : Nat) where
  a : (y : Nat) (p : Id x y) → Nat
  a z (refl w) = w

test : M.a 7 3 3 (refl 3) ≡ 3
test = refl
