-- One of two modules of the same shape: their instances have the same
-- NameId counter, and the order is that of the module name hashes.
module InstDepTieA where

open import InstDepK

instance
  tie : K2
  tie = k2 yes
  {-# INCOHERENT tie #-}
