{-# OPTIONS -Wignore #-}
module RejIgnoreUnsolved where
data Bool : Set where
  true false : Bool
x : Bool
x = {!!}
