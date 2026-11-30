-- `X ≡ F z` at `z : Unit`: `z` is not in X's spine, but its type is a
-- singleton, so the occurs check replaces it by `unit` (MetaVars/Occurs.hs
-- Var case, isSingletonType) and X := F unit.  Succeed/Issue593's bla7.
-- The second row nests: `Sing` is a function type into a record whose
-- fields are themselves singletons (isSingletonType' abstracts over telView).
module AccSingletonOccurs where

data _≡_ {A : Set₁} (a : A) : A → Set where
  refl : a ≡ a

record Unit : Set where
  constructor unit

bla7 : (F : Unit → Set) →
  let X : Set
      X = _
  in (z : Unit) → X ≡ F z
bla7 F z = refl

record R (A : Set) : Set where
  constructor r
  field
    f1 : A → Unit
    f2 : A

Sing : Set₁
Sing = (A : Set) → A → R (A → Unit)

test : (F : Sing → Set) →
  let X : Set
      X = _
  in (z : Sing) → X ≡ F z
test F z = refl
