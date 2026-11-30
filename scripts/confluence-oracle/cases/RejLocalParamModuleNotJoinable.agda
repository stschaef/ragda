{-# OPTIONS --rewriting --local-confluence-check #-}
-- Two rules of a parameterised module with a top-level critical pair that
-- does not join: RewriteNonConfluent, checked under inTopContext.
module RejLocalParamModuleNotJoinable where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
module _ (A : Set) where
  postulate
    D : Set
    a b : D
    f : D → D → D
    r1 : (x : D) → f x (f a x) ≡ a
    r2 : (x y : D) → f x (f y x) ≡ b
  {-# REWRITE r1 r2 #-}
