-- `expandProjectedVars` (MetaVars.hs:1547): solving X needs the record
-- variables x and y eta-expanded, and the projections are inside a record
-- constructor (Succeed/Issue1316's shape, self-contained).
module AccProjectedVars where

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    proj₁ : A
    proj₂ : B
open _×_

module _ (A : Set) where

  mutual
    X : A × A → A
    X = _

    test : (x y : A × A) → X (proj₁ x , proj₁ y) ≡ proj₁ x
    test x y = refl

  verify : ∀ {p} → X p ≡ proj₁ p
  verify = refl
