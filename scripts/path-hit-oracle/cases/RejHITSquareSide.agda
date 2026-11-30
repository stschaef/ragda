{-# OPTIONS --cubical #-}
module RejHITSquareSide where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_; primIMin to _∧_)
open import Agda.Builtin.Cubical.Path

-- a nested path: a square whose boundary is `loop` on all four sides
data T : Set where
  pt : T
  p  : pt ≡ pt
  sq : PathP (λ i → p i ≡ p i) p p

data Bool : Set where
  true false : Bool

-- `sq i j` at `j = i0` is `p i`; this clause disagrees there
f : T → T
f pt = pt
f (p i) = p i
f (sq i j) = pt
