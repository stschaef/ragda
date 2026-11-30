{-# OPTIONS --cubical #-}
module RejClauseBoundaryModule where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_; primIMin to _∧_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

module M (n : Nat) where
  bad : n ≡ suc n
  bad i = n
