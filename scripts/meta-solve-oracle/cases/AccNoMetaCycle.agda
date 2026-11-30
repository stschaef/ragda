-- Succeed/Issue234's signature as a postulate.  Checking it prunes `_39`'s third
-- argument inside the occurs check; storing the unrewritten solution made
-- `_43 := it (_39 @2 @1 (_43 @2 @1 @0)) @1` -- a cyclic meta store.  The
-- oracle runs this row with RAGDA_CHECK_META_CYCLES=1 and fails on CYCLE.
-- There was a problem with reordering telescopes.
module AccNoMetaCycle where

postulate
  A : Set
  P : A → Set

data List : Set where
  _∷ : A → List

data _≅_ {x : A}(p : P x) : ∀ {y} → P y → Set where
  refl : p ≅ p

data _≡_ (x : A) : A → Set where
  refl : x ≡ x

data Any (x : A) : Set where
  here : P x → Any x

it : ∀ {x : A} → Any x → A
it {x} (here _) = x

prf : ∀ {x : A}(p : Any x) → P (it p)
prf (here px) = px

postulate
  foo : (x : A) (p : Any x) →
      (f : ∀ {y} → it p ≡ y → P y) →
      f refl ≅ prf p →
      Set₁
