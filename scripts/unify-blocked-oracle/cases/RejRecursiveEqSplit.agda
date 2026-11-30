module RejRecursiveEqSplit where

open import Agda.Builtin.Equality

-- Solving A := P x would need x : A first: UnifyRecursiveEq (Unify.hs:913),
-- so the split on refl is stuck (SplitError.UnificationStuck).
f : (A : Set) (P : A → Set) (x : A) → P x ≡ A → Set
f A P x refl = A
