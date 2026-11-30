module B where
open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

infixl 6 _⊕_
infixl 7 _⊗_

_⊕_ : Nat → Nat → Nat
_⊕_ = _+_

_⊗_ : Nat → Nat → Nat
_⊗_ = _*_

if_then_else_ : {A : Set} → Nat → A → A → A
if zero  then x else y = y
if suc _ then x else y = x

data Wrap : Set where
  ⟨_⟩ : Nat → Wrap

unwrap : Wrap → Nat
unwrap ⟨ n ⟩ = n

syntax unwrap w = ⌊ w ⌋
