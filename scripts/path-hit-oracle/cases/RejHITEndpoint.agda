{-# OPTIONS --cubical #-}
module RejHITEndpoint where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_; primIMin to _∧_)
open import Agda.Builtin.Cubical.Path

data S¹ : Set where
  base : S¹
  loop : base ≡ base

-- loop's endpoint is base, not something else
data T : Set where
  a b : T
  p : a ≡ b

bad : p i0 ≡ b
bad i = b
