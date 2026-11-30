{-# OPTIONS --rewriting --confluence-check #-}
-- A rule on a constructor under the global check: agda 2.9.0 rejects
-- it (the triangle property for wrap fails).
module RejGlobalConHeadTriangle where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data L (A : Set) : Set where
  nil : L A
  wrap : L A → L A
postulate
  unwrap : {A : Set} (x : L A) → wrap x ≡ x
{-# REWRITE unwrap #-}
t : {A : Set} (x : L A) → wrap (wrap x) ≡ x
t x = refl
