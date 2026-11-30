{-# OPTIONS --cubical #-}
module AccHITMetaTargets where
open import Agda.Builtin.Cubical.Path

data T : Set where
  t : T
  sq : ∀ (a : T) b → a ≡ b

data U : Set where
  u : U
  sq2 : ∀ a → a ≡ u

data V : Set where
  v : V
  sq3 : ∀ a → v ≡ a

data W : Set where
  w : W
  sq4 : (a : _) → a ≡ w
