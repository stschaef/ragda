{-# OPTIONS --cubical #-}
-- `_A := p i` for a line of types `p : A ≡ A'`: `checkSolutionSort` needs
-- `sortOf (p i)`, which is `sortOfE`'s `IApply` arm (Sort.hs:246).
-- Cubical.Data.Sigma.Properties' `Σ-cong-fst` is this shape.
module AccSolveToTypeLine where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

id' : {X : Set} → X → X
id' x = x

acc : (A A' : Set) (p : A ≡ A') (i : I) → p i → p i
acc A A' p i = id'
