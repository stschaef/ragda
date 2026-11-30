-- primQNameFixity = nameFixity . qnameName (Primitive.hs:997), encoded by
-- ToTerm Fixity' (Primitive.hs:221-265).
module AccQNameFixity where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Float
open import Agda.Builtin.Reflection

_⊕_ : Nat → Nat → Nat
x ⊕ y = x
infixl 6 _⊕_

_⊗_ : Nat → Nat → Nat
x ⊗ y = y
infixr 7.5 _⊗_

_≈_ : Nat → Nat → Set
x ≈ y = x ≡ y
infix 4 _≈_

plain : Nat
plain = 0

module M where
  _⊛_ : Nat → Nat → Nat
  x ⊛ y = x
  infixl 3 _⊛_

open M renaming (_⊛_ to _⊙_)

_ : primQNameFixity (quote _⊕_) ≡ fixity left-assoc (related 6.0)
_ = refl

_ : primQNameFixity (quote _⊗_) ≡ fixity right-assoc (related 7.5)
_ = refl

_ : primQNameFixity (quote _≈_) ≡ fixity non-assoc (related 4.0)
_ = refl

_ : primQNameFixity (quote plain) ≡ fixity non-assoc unrelated
_ = refl

_ : primQNameFixity (quote _∷_) ≡ fixity right-assoc (related 5.0)
_ = refl

_ : primQNameFixity (quote _+_) ≡ fixity left-assoc (related 6.0)
_ = refl

_ : primQNameFixity (quote M._⊛_) ≡ fixity left-assoc (related 3.0)
_ = refl
