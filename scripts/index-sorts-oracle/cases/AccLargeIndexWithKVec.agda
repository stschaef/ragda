-- A data type indexed by a type, with K: Set₁ ≤ Set fails, but without
-- --without-K there is no checkIndexSorts, and `yes` has no argument for
-- fitsIn to reject.
module AccLargeIndexWithKVec where

data ⊤ : Set where
  tt : ⊤

data IsTop : Set → Set where
  yes : IsTop ⊤

y : IsTop ⊤
y = yes
