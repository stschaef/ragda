module CubicalBare where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

refl' : {A : Set} {x : A} → x ≡ x
refl' {x = x} = λ i → x
