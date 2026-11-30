{-# OPTIONS --cubical #-}
-- The twin of AccWithPathDelta1: the with-function's clauses are checked
-- against the boundary `f b p i0 = b`, and `true` is not `b`.  A
-- with-function typed by a plain Π in `i` would lose this check.
module RejWithPathDelta1Boundary where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

f : (b : Bool) (p : b ≡ b) → b ≡ b
f b p i with p i
... | true  = true
... | false = b
