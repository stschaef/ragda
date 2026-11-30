module RejCancelNonZeroSwap where

open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Bool

not : Bool → Bool
not true = false
not false = true

infix 4 _≤_
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n}                 → zero  ≤ n
  s≤s : ∀ {m n} (m≤n : m ≤ n) → suc m ≤ suc n

data ⊥ : Set where
record ⊤ : Set where

T : Bool → Set
T true = ⊤
T false = ⊥

record NonZero (n : ℕ) : Set where
  field
    nonZero : T (not (n == 0))

+-cancelˡ-≤ : ∀ m n o → m + n ≤ m + o → n ≤ o
+-cancelˡ-≤ zero    _ _ le       = le
+-cancelˡ-≤ (suc m) _ _ (s≤s le) = +-cancelˡ-≤ m _ _ le

*-cancelʳ-≤ : ∀ m n o .{{_ : NonZero o}} → m * o ≤ n * o → m ≤ n
*-cancelʳ-≤ zero    _       _         _  = z≤n
*-cancelʳ-≤ (suc m) (suc n) o@(suc _) le =
  s≤s (*-cancelʳ-≤ n m o (+-cancelˡ-≤ _ _ _ le))
