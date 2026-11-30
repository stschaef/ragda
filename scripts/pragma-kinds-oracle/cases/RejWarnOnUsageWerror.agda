{-# OPTIONS -Werror #-}
module RejWarnOnUsageWerror where
data Bool : Set where
  true false : Bool
b : Bool
b = true
{-# WARNING_ON_USAGE b "do not use b" #-}
c : Bool
c = b
