module RejNotPositiveAfterFits where
-- The fitsIn warning has the smaller range, so it is the first one printed.
data D : Set where
  c : Set → D
data Bad : Set where
  c : (Bad → Bad) → Bad
