module RejFitsAfterNotPositive where
data Bad : Set where
  c : (Bad → Bad) → Bad
data D : Set where
  c : Set → D
