{-# OPTIONS --cubical #-}
-- `Succeed/Issue3628`: a fall-through split of a system expands the later
-- clauses' catch-alls into its branch.  `nextSplit` reports `isRecP =
-- properSplit p`, true for a `conPFallThrough` pattern, and `splitOn` with
-- `single` forces the expansion (`CompiledClause/Compile.hs`).  Without it
-- `foo i0 i1 k o` was stuck on the `i0` branch's `case k`, the `(j = i1)`
-- clause unreachable from there.
module AccSystemFallThrough where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

data S : Set where
  base other : S

foo : ∀ i j k → Partial _ S
foo i j k (i = i0)(k = i1) = base
foo i j k (j = i1)         = base

testf : ∀ k (o : IsOne i1) → foo i0 i1 k o ≡ base
testf k o i = base
