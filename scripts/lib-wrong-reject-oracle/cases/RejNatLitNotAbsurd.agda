-- Twin of AccNatLitAbsurd at `m ≤ suc n`: now {suc m} {0} is NOT absurd
-- (s≤s z≤n : 1 ≤ 1), so leaving it out is a coverage error.
module RejNatLitNotAbsurd where

open import Agda.Builtin.Nat renaming (Nat to ℕ)

infix 4 _≤_
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n}                 → zero  ≤ n
  s≤s : ∀ {m n} (m≤n : m ≤ n) → suc m ≤ suc n

record ⊤ : Set where

f : ∀ {m n} → m ≤ suc n → ⊤
f {0}     {0}     _       = _
f {0}     {suc n} _       = _
f {suc m} {suc n} (s≤s p) = _
