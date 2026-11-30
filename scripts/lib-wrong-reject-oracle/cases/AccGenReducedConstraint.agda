-- A constraint is parked reduced (`c <- reduce =<< instantiateFull c`,
-- addConstraintTCM, Constraints.hs:85).  Checking `p : P x` against
-- `x' ∈ P` parks `P x =< P x'`, not `P x =< _∈_ {a} {ℓ} {A} x' P`; the
-- unreduced form made the metas of P's own type (`a`, `A`, `ℓ`)
-- "constrained" for generalisation, so they were neither generalised nor
-- solved.  stdlib Data.List.Relation.Unary.Any.Properties (map-cong) and a
-- 143-module cone exited 42 [UnsolvedConstraints].
module AccGenReducedConstraint where

open import Agda.Primitive

data _≡_ {a} {A : Set a} (x : A) : A → Set a where
  refl : x ≡ x

cong : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

data List {a} (A : Set a) : Set a where
  [] : List A
  _∷_ : A → List A → List A

module U where
  private
    variable
      a ℓ ℓ₁ ℓ₂ : Level
      A : Set a

  Pred : ∀ {a} → Set a → (ℓ : Level) → Set (a ⊔ lsuc ℓ)
  Pred A ℓ = A → Set ℓ

  _∈_ : A → Pred A ℓ → Set _
  x ∈ P = P x

  _⊆_ : Pred A ℓ₁ → Pred A ℓ₂ → Set _
  P ⊆ Q = ∀ {x} → x ∈ P → x ∈ Q

open U

module AnyM where
  private
    variable
      a p q : Level
      A : Set a
      P Q : Pred A p

  data Any {A : Set a} (P : Pred A p) : Pred (List A) (a ⊔ p) where
    here  : ∀ {x xs} (px  : P x)      → Any P (x ∷ xs)
    there : ∀ {x xs} (pxs : Any P xs) → Any P (x ∷ xs)

  map : P ⊆ Q → Any P ⊆ Any Q
  map g (here px)   = here (g px)
  map g (there pxs) = there (map g pxs)

open AnyM

private
  variable
    a p q : Level
    A : Set a
    P Q : Pred A p
    xs : List A

postulate
  mc : (f : P ⊆ Q) → (∀ {x} (p : P x) → f p ≡ f p) → Set

map-cong : (f g : P ⊆ Q) → (∀ {x} (p : P x) → f p ≡ g p) →
          (p : Any P xs) → map f p ≡ map g p
map-cong f g hyp (here  p) = cong here (hyp p)
map-cong f g hyp (there p) = cong there (map-cong f g hyp p)
