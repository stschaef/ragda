{-# OPTIONS --cubical #-}
module AccHITPathConsTypes where
open import Agda.Builtin.Cubical.Path

data T : Set where
  t : T
  sq : (a b : T) → a ≡ b

data U : Set where
  u : U
  sq2 : u ≡ u

data V : Set where
  v : V
  sq3 : (a : V) → a ≡ v
