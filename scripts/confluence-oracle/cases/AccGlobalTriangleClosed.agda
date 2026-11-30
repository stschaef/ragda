{-# OPTIONS --rewriting --confluence-check #-}
-- RejGlobalMissingRule with the missing rule f zero ↦ suc zero added first:
-- the triangle closes and the module is accepted.
module AccGlobalTriangleClosed where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  f g : Nat → Nat
  g-zero  : g zero ≡ zero
  f-zero  : f zero ≡ suc zero
  f-gzero : f (g zero) ≡ suc zero

{-# REWRITE g-zero #-}
{-# REWRITE f-zero #-}
{-# REWRITE f-gzero #-}

test : f (g zero) ≡ suc zero
test = refl
