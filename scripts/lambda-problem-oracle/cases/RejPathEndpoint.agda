{-# OPTIONS --cubical #-}
module RejPathEndpoint where

open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

p : true ≡ false
p = λ i → true
