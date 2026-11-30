{-# OPTIONS --cubical #-}
module AccPathClauseModule where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_; primIMin to _∧_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

module M (n : Nat) where
  good : n ≡ n
  good i = n

h : (n : Nat) → n ≡ n
h n = λ { i → n }

k : Bool → zero ≡ zero
k true i = zero
k false = λ _ → zero

-- dependent: second path argument
sq : (n : Nat) → (λ (_ : I) → n) ≡ (λ _ → n)
sq n i j = n

-- path of paths, endpoints of the outer path are themselves paths
twice : (p : zero ≡ zero) → p ≡ p
twice p i j = p j
