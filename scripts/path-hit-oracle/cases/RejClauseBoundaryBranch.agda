{-# OPTIONS --cubical #-}
module RejClauseBoundaryBranch where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_; primIMin to _∧_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

-- split on Bool, one branch bad
f : Bool → zero ≡ zero
f true i = zero
f false i = suc zero
