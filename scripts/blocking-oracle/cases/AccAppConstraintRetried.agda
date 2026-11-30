module AccAppConstraintRetried where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

postulate P : Nat → Set

f : (a b : Nat) (x : P (a + b)) (e : b ≡ b) → P (a + b)
f a b x e = x

-- The same spine as RejModAppConstraint, as an ordinary application: no
-- noConstraints, and the wake-up that ends the declaration retries
-- `?a + n = m + n`.
g : (m n : Nat) (x : P (m + n)) → P (m + n)
g m n x = f _ _ x (refl {x = n})
