{-# OPTIONS --rewriting --confluence-check #-}
module AccParamModuleGlobalConfluence where
-- The global check in a parameterised module: sortRulesOfSymbol orders `f`'s
-- rules under the module's context (Confluence.hs:463).  `f a ↦ a` is an
-- instance of `f x ↦ a`, so the two are joinable.
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
module _ (A : Set) (a : A) where
  postulate
    f : A → A
    r1 : (x : A) → f x ≡ a
    r2 : f a ≡ a
  {-# REWRITE r1 r2 #-}
  test : (x : A) → f (f x) ≡ a
  test x = refl
