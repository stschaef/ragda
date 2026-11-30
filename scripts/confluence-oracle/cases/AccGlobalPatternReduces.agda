{-# OPTIONS --rewriting --confluence-check #-}
-- patternFrom reduces the argument g zero to zero (only RewriteNoMatch is
-- withheld), so the second rule is f zero ↦ suc zero and nothing is
-- missing: agda accepts, and so must ragda.
module AccGlobalPatternReduces where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  f g : Nat → Nat
  g-zero  : g zero ≡ zero
  f-gzero : f (g zero) ≡ suc zero

{-# REWRITE g-zero #-}
{-# REWRITE f-gzero #-}

test : f zero ≡ suc zero
test = refl
