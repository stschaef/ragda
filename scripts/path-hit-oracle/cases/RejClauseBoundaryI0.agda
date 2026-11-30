{-# OPTIONS --cubical #-}
module RejClauseBoundaryI0 where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

bad : zero ≡ suc zero
bad i = zero
