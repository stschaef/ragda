module RejNotPositive where
data Bad : Set where
  c : (Bad → Bad) → Bad
