open import Agda.Builtin.Equality

module MakeCaseFlatParams (A : Set) where

data Nat : Set where
  zero : Nat
  suc : Nat → Nat

data B : Set where
  t f : B

test₃ : ∀ (m : Nat) → (b : B) → {k : Nat} → Nat → Set
test₃ m b {k} x = aux {m} refl x
  where
  aux : ∀{n} → m ≡ n → Nat → Set
  aux refl y = {!m!}

test₄ : ∀ (m : Nat) → (b : B) → {k : Nat} → Nat → Set
test₄ m b {k} x = aux {m} refl x
  where
  aux : ∀{n} → m ≡ n → Nat → Set
  aux refl y = {!y!}

test₅ : ∀ (m : Nat) → (b : B) → {k : Nat} → Nat → Set
test₅ m b {k} x = aux {m} refl x
  where
  aux : ∀{n} → m ≡ n → Nat → Set
  aux refl y = {!k!}

test₆ : ∀ (m : Nat) → (b : B) → {k : Nat} → Nat → Set
test₆ m b {k} x = aux {m} refl x
  where
  aux : ∀{n} → m ≡ n → Nat → Set
  aux refl y = {!b!}

test₇ : ∀ (m : Nat) → (b : B) → {k : Nat} → Nat → Set
test₇ m b {k} x = aux {m} refl x
  where
  aux : ∀{n} → m ≡ n → Nat → Set
  aux refl y = {!n!}

test₈ : ∀ (m : Nat) → (b : B) → {k : Nat} → Nat → Set
test₈ m b {k} x = aux {m} refl x
  where
  aux : ∀{n} → n ≡ m → Nat → Set
  aux refl y = {!n!}

test₉ : ∀ (m : Nat) → (b : B) → {k : Nat} → Nat → Set
test₉ m b {k} x = aux {suc m} refl x
  where
  aux : ∀{n} → n ≡ suc m → Nat → Set
  aux refl y = {!y!}
