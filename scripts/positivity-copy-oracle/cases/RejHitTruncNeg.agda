-- ragda-error: NotStrictlyPositive
-- A function on a HIT whose path constructor has a recursive argument, so
-- the coverage checker's hcomp clause recurses into F.  D occurs negatively
-- in the point clause only; the path clause is F's own recursive call.  The
-- tail proves ⊥.
{-# OPTIONS --cubical #-}
module RejHitTruncNeg where

open import Agda.Builtin.Cubical.Path

data ⊥ : Set where
data ⊤ : Set where
  tt : ⊤

data T (A : Set) : Set where
  pt : A → T A
  sq : (x : T A) → x ≡ x

mutual
  data D : Set where
    c : F (pt tt) → D

  F : T ⊤ → Set
  F (pt _)   = D → ⊥
  F (sq x i) = F x

bad : D → ⊥
bad (c f) = f (c f)

boom : ⊥
boom = bad (c bad)
