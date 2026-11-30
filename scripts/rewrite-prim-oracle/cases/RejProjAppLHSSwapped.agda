{-# OPTIONS --rewriting #-}
module RejProjAppLHSSwapped where
-- AccProjAppLHS, with the right-hand side's arguments the other way round.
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
test : (x y : A) → P (g x y) → P (f x .app y)
test x y p = p
