{-# OPTIONS --rewriting #-}
-- A rule in a parameterised module (Rewriting.hs:281 folds the context
-- telescope into it): inside M it fires on M's parameter, and outside M,
-- where freeVarsToApply is empty, the parameter is a pattern variable.
module AccRuleModuleParam where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A B : Set
  f g : A → B
module M (x : A) where
  postulate
    rx : f x ≡ g x
  {-# REWRITE rx #-}
  t : f x ≡ g x
  t = refl
t' : (y : A) → f y ≡ g y
t' y = refl
