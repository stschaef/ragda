module RejRewriteVarWrong where

open import RMBase

-- The rewrite fires on x only: P (suc x) is not P zero.
f : ∀ x → P (suc x)
f x rewrite bla x = p
