{-# OPTIONS --cubical #-}
-- A with-clause over a path whose right-hand side mentions a definition of
-- the enclosing parameterised module.  The module parameters reach it
-- through `buildLHSSubstitutions`' `paramSub`, which weakens by
-- `numPats - arity_a` with `arity_a <- arityPiPath a` (`Rules/LHS.hs:770`):
-- the path binder of the with-function's type counts.  Counting only `Pi`s
-- put every parameter off by one (`Cubical.HITs.FiniteMultiset.Properties`'s
-- `remove1`, a level compared with the interval variable).
module AccWithPathModuleParam where

open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

module _ {ℓ} {A : Set ℓ} (d e : A) where
  kd : A
  kd = d

  -- The interval variable in Δ₁ (after the parameters `p i` mentions).
  f : (p : d ≡ e) → kd ≡ kd
  f p i with p i
  ... | _ = kd

  -- The interval variable in Δ₂, and a `where` under the with-clause.
  g : (b : Bool) → kd ≡ kd
  g b i with b
  ... | true  = h i
    where
      h : kd ≡ d
      h = λ _ → kd
  ... | false = kd
