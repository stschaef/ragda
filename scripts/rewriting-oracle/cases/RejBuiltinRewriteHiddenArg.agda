{-# OPTIONS --rewriting #-}
-- Fail/Issue1990: the final two arguments must both be visible.
module RejBuiltinRewriteHiddenArg where
data _≅_ {ℓ} {A : Set ℓ} (x : A) : {B : Set ℓ} → B → Set where
  refl : x ≅ x
{-# BUILTIN REWRITE _≅_ #-}
