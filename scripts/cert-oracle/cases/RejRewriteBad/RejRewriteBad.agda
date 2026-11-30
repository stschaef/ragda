-- A `{-# REWRITE #-}` naming something that is not a rewrite rule.
--
-- `agda` 2.9.0 rejects this.  `scope_check_pragma` drops every non-`BUILTIN`
-- pragma with nothing recording it, so if the `D::Pragma` arm of
-- `certifiable_decl` is ever loosened this file becomes an exit 0: the
-- checker never sees the pragma at all and therefore never objects to it.
--
-- Today it is rejected for a *different* reason — `--rewriting` is refused at
-- scope-check time — so this case is a tripwire for when `--rewriting` lands
-- rather than a live measurement of the pragma path.  It must stay rejected
-- across that change.
{-# OPTIONS --rewriting #-}
module RejRewriteBad where

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

{-# BUILTIN EQUALITY _≡_ #-}

postulate
  A             : Set
  notAnEquation : A

{-# REWRITE notAnEquation #-}
