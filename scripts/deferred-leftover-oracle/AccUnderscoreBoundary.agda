{-# OPTIONS --cubical --allow-unsolved-metas #-}
-- 1lab Talks.Topos2024's `what`: the `_`s are left with the faces
-- `_x h x y i0 = x`, `_y h x y i1 = y`.  agda: accepts.
module AccUnderscoreBoundary where
open import Agda.Builtin.Cubical.Path

postulate A : Set

what : ((x y : A) → x ≡ y) → (x y : A) → x ≡ y
what h x y i = h _ _ i
