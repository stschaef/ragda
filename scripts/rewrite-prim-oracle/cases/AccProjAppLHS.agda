{-# OPTIONS --rewriting #-}
module AccProjAppLHS where
-- A projection followed by an application, and a pattern variable before
-- it: `f x .app y` (Succeed/Issue4158, Issue7034-2 shapes).
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
record Fun (A : Set) : Set where
  field app : A → A
open Fun
postulate
  A : Set
  P : A → Set
  f : A → Fun A
  g : A → A → A
  rew : (x y : A) → f x .app y ≡ g y x
{-# REWRITE rew #-}
test : (x y : A) → P (g y x) → P (f x .app y)
test x y p = p
