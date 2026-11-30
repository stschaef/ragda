{-# OPTIONS --guardedness #-}
module AccCoPatternDiscarded where
data Unit : Set where tt : Unit
record S : Set where
  coinductive; pattern; constructor _∷_
  field hd : Unit
        tl : S
open S
{-# INLINE _∷_ #-}
ones : S
ones = tt ∷ ones
