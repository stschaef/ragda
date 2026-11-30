{-# OPTIONS --cubical-compatible #-}
module AccIsEmptyCubCompatIndexed where

data P (A : Set₁) : A → Set₁ where
  p : ∀ x → P A x

data D : Set → Set₁ where
  d : ∀ A → D A

data ⊥ : Set where

record R (A : Set) : Set₁ where
  field
    px : P (D A) (d A)
    bot : ⊥

g : ∀ A → R A → Set
g A ()
