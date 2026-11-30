module RejPLCopy where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

module M (X : Set) where
  record P (A : Set) : Set where
    constructor mk
    field the : A

  get : (A : Set) → P A → A
  get A p = P.the p

module N (Y Z : Set) = M (Y → Z)

-- The copy must still compute to the principal argument's field.
bad : N.get Bool Nat Bool (N.mk true) ≡ false
bad = refl
