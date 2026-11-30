-- FlexRemoval's shape: `D = D₂ _x` is solved by inverting `D₂ (unit₂ y) = D`,
-- and the meta for `y : Unit` is eta-expanded on creation (newTelMeta).
module AccInjectivityEta where

record Unit : Set where

data Unit₂ : Set where
  unit₂ : Unit → Unit₂

mutual
  data D : Set where
    c₁ : D
    c₂ : (x : Unit₂) → (Unit → D₂ x) → D

  D₂ : Unit₂ → Set
  D₂ (unit₂ x) = D

foo : D
foo = c₂ _ (λ y → c₁)
