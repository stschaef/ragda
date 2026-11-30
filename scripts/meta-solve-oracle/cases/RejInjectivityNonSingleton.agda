-- As AccInjectivityEta, but the inverted clause variable has type Bool: the
-- inversion makes `_x := two _y` and `_y : Bool` must stay unsolved.
module RejInjectivityNonSingleton where

data Bool : Set where
  true false : Bool

data Two : Set where
  two : Bool → Two

mutual
  data D : Set where
    c₁ : D
    c₂ : (x : Two) → (Bool → D₂ x) → D

  D₂ : Two → Set
  D₂ (two x) = D

foo : D
foo = c₂ _ (λ y → c₁)
