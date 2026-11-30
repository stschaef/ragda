{-# OPTIONS --cubical #-}
-- The twin of AccWithPathCon: `base0` in the `false` branch breaks the
-- boundary at `i1` (`f b base1 = base1`).
module RejWithPathConBoundary where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

data Seg : Set where
  base0 base1 : Seg
  seg : base0 ≡ base1

not : Bool → Bool
not true  = false
not false = true

f : Bool → Seg → Seg
f b base0 = base0
f b base1 = base1
f b (seg i) with not b
... | true  = seg i
... | false = base0
