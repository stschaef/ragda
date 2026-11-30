module RejNotPositiveAndFitsSameData where
-- Fail/UnsolvableLevelConstraintsInDataDef: the positivity warning is raised
-- after the fitsIn ones, and its range (the declaration) is the smaller.
data _≡_ {a} {A : Set a} (x : A) : A → Set a where
  refl : x ≡ x
data D : Set₁ where
  abs : ∀ E → D ≡ E → (E → D) → D
