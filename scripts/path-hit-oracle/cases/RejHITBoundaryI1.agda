{-# OPTIONS --cubical #-}
module RejHITBoundaryI1 where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_; primIMin to _∧_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

data Interval : Set where
  l r : Interval
  seg : l ≡ r

-- wrong at i1 only
toNat : Interval → Nat
toNat l = 0
toNat r = 1
toNat (seg i) = 0
