module RejDataFitsTwice where
-- Both arguments are compared: the first failure does not stop the check.
data D : Set where
  c : Set → Set₁ → D
