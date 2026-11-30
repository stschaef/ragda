{-# OPTIONS --rewriting --local-confluence-check #-}
-- lsuc (m ℓ) is a PTerm (patternFrom done), so r1 binds no ℓ and is dropped.
module AccLocalSubLevelPTerm where
open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  B : Set
  L : Level → Set
  m : Level → Level
  r1 : ∀ ℓ → L (ℓ ⊔ lsuc (m ℓ)) ≡ B
  r2 : ∀ ℓ → m ℓ ≡ ℓ
{-# REWRITE r1 r2 #-}
