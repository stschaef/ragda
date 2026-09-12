module RejPosBasic where

data ⊥ : Set where

-- Classic: must be [NotStrictlyPositive].
data Bad : Set where
  bad : (Bad → ⊥) → Bad
