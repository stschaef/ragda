module RejEtaPragmaWrongRecord where
{-# ETA_EQUALITY #-}
record Q : Set where
  inductive
  field g : Q
record R : Set where
  inductive
  field f : R
