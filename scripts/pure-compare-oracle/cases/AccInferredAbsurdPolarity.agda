module AccInferredAbsurdPolarity where

-- The sibling of RejInferredAbsurdPolarity: the same definition, with the
-- proof arguments equal, and the inferred absurd clauses not getting in the
-- way of reduction at a canonical index.

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

data _≤_ : (m n : Nat) → Set where
  z≤n : ∀ {n}                 → zero  ≤ n
  s≤s : ∀ {m n} (m≤n : m ≤ n) → suc m ≤ suc n

≤-pred : ∀ {m n} → suc m ≤ suc n → m ≤ n
≤-pred (s≤s m≤n) = m≤n

data Fin : Nat → Set where
  fzero : (n : Nat) → Fin (suc n)
  fsuc  : (n : Nat) (i : Fin n) → Fin (suc n)

inject≤ : ∀ m n → Fin m → m ≤ n → Fin n
inject≤ m (suc n) (fzero _)   le = fzero _
inject≤ m (suc n) (fsuc m' i) le = fsuc _ (inject≤ m' n i (≤-pred le))

test : ∀ {m n} (i : Fin m) (m≤n : m ≤ n)
     → inject≤ m n i m≤n ≡ inject≤ m n i m≤n
test i m≤n = refl

test2 : ∀ {n} (le : 1 ≤ suc n) → inject≤ 1 (suc n) (fzero 0) le ≡ fzero n
test2 le = refl
