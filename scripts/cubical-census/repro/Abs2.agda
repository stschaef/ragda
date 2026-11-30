{-# OPTIONS --cubical #-}
module Abs2 where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_)
sys2 : ∀ i j → Partial (i ∨ (i ∧ j)) Set₁
sys2 i j = λ { (i = i1)          → Set
             ; (i = i1) (j = i1) → Set
             }
sys : ∀ i → Partial (i ∨ ~ i) Set₁
sys i (i = i0) = Set
sys i (i = i1) = Set → Set
