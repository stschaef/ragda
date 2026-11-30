{-# OPTIONS --rewriting #-}
module AccPlusZero where
-- A rule headed by `_+_`, which BUILTIN NATPLUS makes a Primitive
-- (Rewriting.hs:458 `Primitive{} -> return ()`).  The rule fires after the
-- primitive's implementation and clauses are stuck (Reduce.hs:787).
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
postulate +zero : ∀ m → m + zero ≡ m
{-# REWRITE +zero #-}
test : (λ m → m + zero) ≡ (λ m → m)
test = refl
