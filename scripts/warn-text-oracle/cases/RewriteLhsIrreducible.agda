{-# OPTIONS --rewriting #-}
module RewriteLhsIrreducible where

-- The twin of RewriteLhsReduces: the second rule is for another symbol, so
-- its left-hand side does not reduce and both rules are added.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
{-# BUILTIN REWRITE _≡_ #-}

postulate
  f g h : Nat → Nat → Nat
  r₁ : ∀ n m → f n m ≡ g m n
  r₂ : ∀ n m → h (suc n) m ≡ g m (suc n)

{-# REWRITE r₁ #-}
{-# REWRITE r₂ #-}

test : ∀ n m → h (suc n) m ≡ f (suc n) m
test n m = refl
