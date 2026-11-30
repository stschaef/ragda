{-# OPTIONS --rewriting --confluence-check #-}
module RejParamModuleGlobalConfluence where
-- `f a` rewrites to `a` by r1 and to `b` by r2: not confluent.
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
module _ (A : Set) (a b : A) where
  postulate
    f : A → A
    r1 : (x : A) → f x ≡ a
    r2 : f a ≡ b
  {-# REWRITE r1 r2 #-}
