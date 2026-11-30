module AccSingleCatchall where

-- The sibling of RejSingleCatchall: the earlier catch-all clause wins.

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data D : Set where
  mk : Bool → D

f : D → Bool → Bool
f (mk true) false = true
f d true = true
f (mk _) _ = false

good : f (mk true) true ≡ true
good = refl

also : f (mk false) false ≡ false
also = refl
