module RejNonvariantWhereParam where

-- The sibling of AccNonvariantWhereParam: here `k` USES the module parameter
-- `n`, so it is not Nonvariant, and `k (suc n) (fs i) i` (whose `fz` case is
-- `suc n`) differs from `k n i i` (whose `fz` case is `n`).

data Nat : Set where
  zero : Nat
  suc : Nat → Nat

data Fin : Nat → Set where
  fz : ∀ {n} → Fin (suc n)
  fs : ∀ {n} → Fin n → Fin (suc n)

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

h : (n : Nat) → Fin n → Nat
h n i = k i where
  k : ∀ {m} → Fin m → Nat
  k fz = n
  k (fs j) = suc (k j)

test : ∀ n (i : Fin n) → h (suc n) (fs i) ≡ suc (h n i)
test n i = refl
