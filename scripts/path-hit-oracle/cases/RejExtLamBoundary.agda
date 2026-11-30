{-# OPTIONS --cubical #-}
module RejExtLamBoundary where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_; primIMin to _∧_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

g : (n : Nat) → n ≡ suc n
g n = λ { i → n }
