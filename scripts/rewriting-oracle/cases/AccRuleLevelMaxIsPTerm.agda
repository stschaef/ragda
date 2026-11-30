{-# OPTIONS --rewriting #-}
-- Succeed/Issue2299 without --confluence-check.  patternFrom turns a level
-- built by _⊔_ (or lsuc) into a PTerm, not a PDef (NonLinPattern.hs:195),
-- so `a ⊔ b` is compared by conversion once a and b are bound by `mekker a
-- b`: at `mekker a a` that is `a ⊔ a = a`, which holds.  As PDef _⊔_ [a,b]
-- the rule only fires on a syntactic `_ ⊔ _` and `fails` is [CannotApply].
module AccRuleLevelMaxIsPTerm where

postulate _↦_ : ∀ {a} {A : Set a} → A → A → Set
{-# BUILTIN REWRITE _↦_ #-}

open import Agda.Primitive

postulate
  mekker : Level → Level → Set
  moomoo : Level → Set → Set
  rew : (a b : Level) → moomoo (a ⊔ b) (mekker a b) ↦ (Level → Level)

{-# REWRITE rew #-}

works : {a b : Level} → moomoo (a ⊔ b) (mekker a b) → Level
works f = f lzero

fails : {a : Level} → moomoo a (mekker a a) → Level
fails f = f lzero
