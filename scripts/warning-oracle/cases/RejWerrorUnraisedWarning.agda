{-# OPTIONS --warning=error -WUnusedImports #-}
module RejWerrorUnraisedWarning where

-- UnusedImports (Scope/UnusedImports) is fatal under -Werror once enabled,
-- and this build does not raise it.  The type checker now runs under
-- -Werror; a run in which it promoted nothing must still end in the -W gate's
-- 86, never in 0.
open import Agda.Builtin.Nat

postulate
  A : Set
