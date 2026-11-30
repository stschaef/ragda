-- Twin of AccQNameFixity: the level is the declared one.
module RejQNameFixityLevel where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Float
open import Agda.Builtin.Reflection

_⊕_ : Nat → Nat → Nat
x ⊕ y = x
infixl 6 _⊕_

_ : primQNameFixity (quote _⊕_) ≡ fixity left-assoc (related 7.0)
_ = refl
