{-# OPTIONS --cubical --allow-unsolved-metas #-}
-- AccUnderscoreBoundary's `_` beside a looping call in the same block, with
-- an earlier hole's faces live.  agda: [TerminationIssue].
module RejUnderscoreBoundaryLoop where
open import Agda.Builtin.Cubical.Path

data S¹ : Set where
  base : S¹
  loop : base ≡ base

data Empty : Set where

example : (p : S¹) → S¹
example base = base
example (loop i) = {! !}

postulate A : Set

what : ((x y : A) → x ≡ y) → (x y : A) → Empty
what h x y = what h (h _ _ i0) y

bad : ((x y : A) → x ≡ y) → A → Empty
bad h a = what h a a
