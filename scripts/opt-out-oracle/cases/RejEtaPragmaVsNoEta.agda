module RejEtaPragmaVsNoEta where
{-# ETA_EQUALITY #-}
record R : Set where
  no-eta-equality
  field f : R → R
