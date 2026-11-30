{-# OPTIONS --guardedness #-}
module RejCoPatternMatch where
data Unit : Set where tt : Unit
record S : Set where
  coinductive; pattern; constructor _∷_
  field hd : Unit
        tl : S
open S
first : S → Unit
first (x ∷ _) = x
