{-# OPTIONS --cubical #-}
module AccPathLam where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

r : zero ≡ zero
r = λ i → zero
