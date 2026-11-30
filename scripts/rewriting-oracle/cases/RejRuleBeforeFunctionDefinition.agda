{-# OPTIONS --rewriting #-}
-- Fail/Issue1651: BeforeFunctionDefinition drops the rule, so a ≡ b by
-- refl must fail.
module RejRuleBeforeFunctionDefinition where
data _==_ {A : Set} (a : A) : A → Set where
  idp : a == a
{-# BUILTIN REWRITE _==_ #-}
postulate
  A : Set
  a b : A
  ax : a == b
r : a == b
{-# REWRITE r #-}
r = ax
t : a == b
t = idp
