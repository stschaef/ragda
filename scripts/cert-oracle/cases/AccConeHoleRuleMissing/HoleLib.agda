{-# OPTIONS --rewriting #-}
module HoleLib where

open import Agda.Primitive
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
{-# BUILTIN REWRITE _≡_ #-}

postulate
  f    : Nat → Nat
  fz   : f zero ≡ zero
  B    : Set
  P    : ∀ {ℓ} → Set (lsuc ℓ) → Set
  m    : Level → Level
  pm   : ∀ ℓ → P (Set (m ℓ)) ≡ B

-- `agda` accepts this module.  This build refuses the pragma: `pm`'s
-- left-hand side has a level pattern whose atom is a defined symbol
-- (`m ℓ`, a `PDef` at `Level`), which `rewriting::PatternFrom::level_pat`
-- does not build.  The whole declaration is rolled back -- `fz` with it.
-- So an importer is checked against a signature in which `f` has no rule
-- and is still injective.  (Earlier holes here were a primitive rule head,
-- a projection LHS and a path elimination, until each was ported.)
{-# REWRITE pm fz #-}
