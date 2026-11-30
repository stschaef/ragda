{-# OPTIONS --cubical #-}
-- AccUnderscoreBoundary without --allow-unsolved-metas.  agda: rejects.
module RejUnderscoreBoundaryNoFlag where
open import Agda.Builtin.Cubical.Path

postulate A : Set

what : ((x y : A) → x ≡ y) → (x y : A) → x ≡ y
what h x y i = h _ _ i
