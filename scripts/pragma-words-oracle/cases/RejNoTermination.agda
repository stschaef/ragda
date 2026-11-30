{-# OPTIONS -WnoTerminationIssue #-}
module RejNoTermination where
data Bool : Set where
  true false : Bool
loop : Bool → Bool
loop b = loop b
