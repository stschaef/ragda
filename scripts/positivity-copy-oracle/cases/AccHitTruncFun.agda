-- The Cubical.Relation.Nullary.Properties shape (`¬→¬∥∥`): a function out of
-- a truncation HIT whose type uses generalised variables.  This port puts
-- the generalisation record `GeneralizeTel` in the function's mutual block
-- (upstream creates it under `noMutualBlock`, Generalize.hs:937), so the
-- record's positivity verdict met the function's hcomp/transp clause and was
-- refused (exit 86) before the DefP-clause skip.  With `{A : Set}` written
-- out it was accepted even then.
{-# OPTIONS --cubical #-}
module AccHitTruncFun where

open import Agda.Primitive
open import Agda.Builtin.Cubical.Path

data ⊥ : Set where

data ∥_∥ {ℓ} (A : Set ℓ) : Set ℓ where
  ∣_∣    : A → ∥ A ∥
  squash : (x y : ∥ A ∥) → x ≡ y

isProp⊥ : (x y : ⊥) → x ≡ y
isProp⊥ ()

private
  variable
    ℓ : Level
    A : Set ℓ

¬→¬∥∥ : (A → ⊥) → ∥ A ∥ → ⊥
¬→¬∥∥ ¬p ∣ a ∣ = ¬p a
¬→¬∥∥ ¬p (squash x y i) = isProp⊥ (¬→¬∥∥ ¬p x) (¬→¬∥∥ ¬p y) i
