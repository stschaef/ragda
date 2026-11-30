{-# OPTIONS --rewriting #-}
module RejUsedArgAbsurd where
-- #5238: a rule proved from an absurd argument the left-hand side does not
-- bind.  Kept, it would make f zero ≡ suc zero hold without a proof of ⊥.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data ⊥ : Set where
postulate f : Nat → Nat
bad-rule : ⊥ → f zero ≡ suc zero
bad-rule ()
{-# REWRITE bad-rule #-}
test : f zero ≡ suc zero
test = refl
