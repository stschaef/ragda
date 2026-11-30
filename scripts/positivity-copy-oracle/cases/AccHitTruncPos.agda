-- The twin of RejHitTruncNeg with D strictly positive in F's point clause.
{-# OPTIONS --cubical #-}
module AccHitTruncPos where

open import Agda.Builtin.Cubical.Path

data ⊤ : Set where
  tt : ⊤

data T (A : Set) : Set where
  pt : A → T A
  sq : (x : T A) → x ≡ x

mutual
  data D : Set where
    leaf : D
    c    : F (pt tt) → D

  F : T ⊤ → Set
  F (pt _)   = ⊤ → D
  F (sq x i) = F x

ex : D
ex = c (λ _ → leaf)
