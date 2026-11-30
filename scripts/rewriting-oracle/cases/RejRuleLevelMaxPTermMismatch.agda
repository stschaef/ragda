{-# OPTIONS --rewriting #-}
-- The twin of AccRuleLevelMaxIsPTerm: the PTerm `a ⊔ b` against plain `a`
-- with b unrelated.  `a ⊔ b = a` does not hold, the rule does not fire,
-- and `f lzero` applies a non-function: agda rejects.
module RejRuleLevelMaxPTermMismatch where

postulate _↦_ : ∀ {a} {A : Set a} → A → A → Set
{-# BUILTIN REWRITE _↦_ #-}

open import Agda.Primitive

postulate
  mekker : Level → Level → Set
  moomoo : Level → Set → Set
  rew : (a b : Level) → moomoo (a ⊔ b) (mekker a b) ↦ (Level → Level)

{-# REWRITE rew #-}

bad : {a b : Level} → moomoo a (mekker a b) → Level
bad f = f lzero
