module AccNonvariantWhereParam where

-- Succeed/Issue44's shape: the module parameters `n i` of a `where`
-- function that never uses them are Nonvariant, and compareElims skips
-- them, so `k (suc n) (fs i) i` and `k n i i` are equal.  Two things hid it:
-- the type of `{m}` was the solved-but-uninstantiated meta `_ n i`
-- (computePolarity reads the type after instantiateDefinitionType), and
-- the recursive call's implicit argument was one too (positivity reads the
-- clauses after instantiateFull).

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
  k fz = zero
  k (fs j) = suc (k j)

test : ∀ n (i : Fin n) → h (suc n) (fs i) ≡ suc (h n i)
test n i = refl
