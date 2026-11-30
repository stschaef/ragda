open import Agda.Builtin.Equality

module MakeCaseFlatReveal (A : Set) where

data Nat : Set where
  suc : {n : Nat} → Nat

data IsSuc : Nat → Set where
  isSuc : ∀{n} → IsSuc (suc {n})

test₃ : ∀ m → IsSuc m → Set
test₃ m p = aux p refl
  where
  aux : ∀{n} → IsSuc n → m ≡ n → Set
  aux isSuc refl = {!n!}

test₆ : ∀ m → IsSuc m → Set
test₆ m p = aux p
  where
  aux : ∀{n} → IsSuc n → Set
  aux isSuc = {!n!}
