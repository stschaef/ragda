module RejInferredAbsurdPolarity where

-- Fail/Issue3692: coverage infers the missing `inject≤ (suc _) zero _ _`
-- cases absurd and ADDS those absurd clauses to the definition
-- (Coverage.hs:170-205).  They match on the proof argument, so it is not
-- Nonvariant and compareElims must compare it.  Without the added clauses
-- (and with clause bodies' metas instantiated) this was a WRONG ACCEPT.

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

test : ∀ {m n} (i : Fin m) (m≤n m≤n' : m ≤ n)
     → inject≤ m n i m≤n ≡ inject≤ m n i m≤n'
test i m≤n m≤n' = refl
