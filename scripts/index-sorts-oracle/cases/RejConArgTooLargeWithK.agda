-- tag: ConstructorDoesNotFitInData
-- fitsIn is not gated on --without-K: a constructor argument must still fit.
module RejConArgTooLargeWithK where

data Err : Set where
  err : (A : Set) → Err
