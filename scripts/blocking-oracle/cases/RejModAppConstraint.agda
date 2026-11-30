module RejModAppConstraint where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

postulate P : Nat → Set

module M (a b : Nat) (x : P (a + b)) (e : b ≡ b) where
  y : P (a + b)
  y = x

-- `x : P (?a + ?b)` parks `?a + ?b = m + n`, blocked on ?a.  The last
-- argument solves ?b, which does not wake it.  The arguments of a module
-- application are checked under noConstraints (Rules/Decl.hs:1073), so the
-- parked constraint is an error, although the wake-up that ends a declaration
-- would retry it and solve `?a + n = m + n`.
module _ (m n : Nat) (x : P (m + n)) where
  module N = M _ _ x (refl {x = n})
