{-# OPTIONS --cubical #-}
-- As AccUnglueBlockedArg, but the postponed `a' =?= prim^unglue ?g` wakes as
-- `a' =?= primSubOut a`, which does not hold.
module RejUnglueBlockedArg where

open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Cubical.Sub
open import Agda.Builtin.Unit

data Wrap {X : Set} (x : X) : Set where
  wrap : Wrap x

data Is {X : Set} : X → Set where
  is : (x : X) → Is x

module _ {A : Set} (φ : I) (T : Partial φ Set) (e : PartialP φ (λ o → T o ≃ A)) where

  k : (g : primGlue A T e) → Wrap (prim^unglue {φ = φ} g) → Is g → ⊤
  k _ _ _ = tt

  test : (t : PartialP φ T) (a : Sub A φ (λ o → equivFun (e o) (t o))) (a' : A) → Wrap a' → ⊤
  test t a a' w = k _ w (is (prim^glue {A = A} {φ = φ} {T = T} {e = e} t (primSubOut a)))
