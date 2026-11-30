-- stdlib Algebra.Properties.Monoid.Mult ×-congˡ: solving ?x := x needs
-- the Carrier argument of _×_ compared (Invariant, not Nonvariant).
module AccPolMultCong where

open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Equality

record RawMonoid : Set₁ where
  field
    Carrier : Set
    _≈_     : Carrier → Carrier → Set
    _∙_     : Carrier → Carrier → Carrier
    ε       : Carrier
    ≈-refl  : ∀ {x} → x ≈ x

module Defs (M : RawMonoid) where
  open RawMonoid M
  _×_ : ℕ → Carrier → Carrier
  0     × x = ε
  suc n × x = x ∙ (n × x)

module Props (M : RawMonoid) where
  open RawMonoid M
  open Defs M

  postulate
    ×-cong : ∀ {m n x y} → m ≡ n → x ≈ y → (m × x) ≈ (n × y)

  ×-congˡ : ∀ {x} {m n} → m ≡ n → (m × x) ≈ (n × x)
  ×-congˡ m≡n = ×-cong m≡n ≈-refl
