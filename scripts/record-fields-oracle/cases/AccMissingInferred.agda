module AccMissingInferred where
data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

record SomeVec (A : Set) : Set where
  field n      : Nat
        unpack : Vec A n

pack : ∀ {A n} → Vec A n → SomeVec A
pack xs = record { unpack = xs }

check : SomeVec.n (pack (zero ∷ (zero ∷ []))) ≡ suc (suc zero)
check = refl
