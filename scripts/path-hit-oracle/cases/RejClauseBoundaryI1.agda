{-# OPTIONS --cubical #-}
module RejClauseBoundaryI1 where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_; primIMin to _∧_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

-- wrong endpoint at i1 only
bad1 : zero ≡ zero
bad1 i = suc zero
