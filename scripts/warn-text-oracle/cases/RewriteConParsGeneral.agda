{-# OPTIONS --rewriting #-}
module RewriteConParsGeneral where

-- The twin of RewriteConParsSpecific: the parameters are the rule's own
-- variables, so the rule is legal and nothing is warned about.
open import Agda.Builtin.Equality
{-# BUILTIN REWRITE _≡_ #-}

data D (A B : Set) : Set where
  c c' : D A B

postulate rew : ∀ {A B : Set} → c {A} {B} ≡ c' {A} {B}

{-# REWRITE rew #-}
