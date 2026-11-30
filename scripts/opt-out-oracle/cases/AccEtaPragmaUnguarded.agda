module AccEtaPragmaUnguarded where
{-# ETA_EQUALITY #-}
record R : Set where
  inductive
  field f : R
