{-# OPTIONS --double-check #-}
module AccSmokeAll where

-- The whole lib-smoke library, every clause body and meta solution of it
-- re-checked.
open import Smoke.Base
open import Smoke.Category
import Smoke.Morphism
open import Smoke.Functor
open import Smoke.Instances
open import Smoke.With
import Smoke.Generalize as G

_ : sort (3 ∷ 1 ∷ 2 ∷ []) ≡ 1 ∷ 2 ∷ 3 ∷ []
_ = refl

_ : G.map 1+_ G.three′ ≡ 8 G.∷ 8 G.∷ 8 G.∷ G.[]
_ = refl
