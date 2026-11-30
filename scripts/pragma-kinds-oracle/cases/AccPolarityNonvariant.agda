module AccPolarityNonvariant where
data Bool : Set where
  true false : Bool
data ⊤ : Set where
  tt : ⊤
data _≡_ {A : Set₁} (x : A) : A → Set where
  refl : x ≡ x
postulate
  F : Set → Set
{-# POLARITY F _ #-}
test : F Bool ≡ F ⊤
test = refl
