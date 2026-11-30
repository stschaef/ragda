{-# OPTIONS --rewriting #-}
module RewriteNotARule where

-- NotARewriteRule, from the scope checker: a variable, and an ambiguous
-- constructor (its candidates are listed).
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data D : Set where c : D
data E : Set where c : E
{-# REWRITE c #-}
module _ (R : Set) where
  {-# REWRITE R #-}
