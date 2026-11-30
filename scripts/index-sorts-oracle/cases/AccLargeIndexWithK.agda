-- Rules/Data.hs:179: checkIndexSorts runs only `whenM withoutKOption`, so
-- with K (the default) an index may live in a larger universe than the type.
module AccLargeIndexWithK where

open import Agda.Primitive

data _≡_ {a} {A : Set a} (x : A) : A → Set where
  refl : x ≡ x

data Bool : Set where
  true false : Bool

data ⊤ : Set where
  tt : ⊤

data ⊥ : Set where

T : Bool → Set
T true  = ⊤
T false = ⊥

ok : T true
ok = tt

same : Set₁ ≡ Set₁
same = refl
