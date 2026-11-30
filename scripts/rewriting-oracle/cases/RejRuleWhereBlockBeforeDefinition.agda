{-# OPTIONS --rewriting #-}
-- A where block is inside its function's mutual block, so a rule there is
-- RewriteBeforeMutualFunctionDefinition (issue 6643) and is dropped; the
-- refl that needs it fails (Fail/RewritingRuleInWhereBlock).
module RejRuleWhereBlockBeforeDefinition where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
postulate
  f g : Nat → Nat
foo : (n : Nat) → f n ≡ g n
foo n = t
  where
  postulate
    r : f n ≡ g n
  {-# REWRITE r #-}
  t : f n ≡ g n
  t = refl
