module RejWarnOnUsageAmbiguous where
data Bool : Set where
  true false : Bool
module A where
  b : Bool
  b = true
module B where
  b : Bool
  b = false
open A
open B
{-# WARNING_ON_USAGE b "which b?" #-}
