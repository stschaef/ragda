module RejShouldBeASortMeta where
-- tag: ShouldBeASort
-- Issue892b: `R.B` is not a type; failConversion against the expected
-- sort metavariable is ShouldBeASort (Conversion/Errors.hs:262-266).

record R : Set₁ where
  field A : Set
        B : A → Set

bad : R.B
bad = ?
