{-# OPTIONS --cubical #-}
module RejNoSplitInterval where
open import Agda.Primitive.Cubical

-- `I` is a BuiltinData with constructors i0/i1, but it must not be split.
data Bool : Set where
  true false : Bool

bad : I → Bool
bad i0 = true
bad i1 = false
