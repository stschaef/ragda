{-# OPTIONS --cubical #-}
module RejPathLamBoundary where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

r : zero ≡ zero
r = λ i → zero

bad : zero ≡ suc zero
bad = λ i → zero
