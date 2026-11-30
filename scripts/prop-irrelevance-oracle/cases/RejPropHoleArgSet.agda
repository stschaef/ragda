{-# OPTIONS --prop #-}
-- The mining is for Prop only: the same shape with the index in Set and a
-- family that does not determine it (a constant function of the index)
-- leaves the meta unsolved.
module RejPropHoleArgSet where

open import Agda.Builtin.Sigma

data V : Set where
  vl vr : V

data W : V → Set where
  w : ∀ v → W v

record PT (A : Set) : Set where
  constructor ı
  field
    pf : A

K : ∀ {k} → W k → Set
K _ = V

Tot : V → Set
Tot k = Σ (PT (W k)) (λ p → K (PT.pf p))

test : ∀ {k} (M : V) → Tot k
test M = ı _ , M
