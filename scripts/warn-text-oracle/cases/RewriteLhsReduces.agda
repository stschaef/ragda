{-# OPTIONS --rewriting #-}
module RewriteLhsReduces where

-- RewriteLHSReduces: the second rule's left-hand side already rewrites by
-- the first.  The body prints the left-hand side and its reduct, in the
-- rule's own telescope (`n` and `m` are the rule's variables).
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
{-# BUILTIN REWRITE _≡_ #-}

postulate
  f g : Nat → Nat → Nat
  r₁ : ∀ n m → f n m ≡ g m n
  r₂ : ∀ n m → f (suc n) m ≡ g m (suc n)

{-# REWRITE r₁ #-}
{-# REWRITE r₂ #-}
