-- tag: ShouldEndInApplicationOfTheDatatype
module RejCtorTargetNotData where

data Nat : Set where
  zero : Nat

-- A constructor whose target is another type (Rules/Data.hs:1886).
data D : Set where
  c : Nat
