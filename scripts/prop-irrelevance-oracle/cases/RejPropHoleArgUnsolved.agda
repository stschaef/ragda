{-# OPTIONS --prop #-}
-- As AccPropHoleArg with nothing to mine the solution from: the irrelevant
-- meta stays unsolved, and an unsolved meta is an error.
module RejPropHoleArgUnsolved where

data V : Set where
  vl vr : V

record ⊤ : Prop where
  constructor tt

data ⊥ : Prop where

≤V : V → V → Prop
≤V vl v = ⊤
≤V vr vr = ⊤
≤V vr vl = ⊥

record PT (P : Prop) : Set where
  constructor ı
  field
    pf : P

test : ∀ {k} → PT (≤V k vr)
test = ı _
