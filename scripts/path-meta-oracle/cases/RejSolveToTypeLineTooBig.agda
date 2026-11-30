{-# OPTIONS --cubical #-}
-- `p i : Set₁` here, so `_X : Set := p i` must fail `checkSolutionSort`:
-- the IApply arm of `sortOfE` has to read the line's own sort, not skip it.
module RejSolveToTypeLineTooBig where
open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

id' : {X : Set} → X → X
id' x = x

rej : (A A' : Set₁) (p : A ≡ A') (i : I) → p i → p i
rej A A' p i = id'
