module RejInlineLiteralSpineLoop where
open import Agda.Builtin.Nat

data T : Set where
  leaf : T
  node : (Nat → T) → T

comp : {A B C : Set} → (B → C) → (A → B) → A → C
comp f g x = f (g x)
{-# INLINE comp #-}

-- An overloaded literal, as in cubical: `1` is `fromNat 1 ⦃ _ ⦄`, whose
-- instance is solved only after the spine (postponeInstanceConstraints), so
-- `K 1` has type `Sel (fromNat 1 ⦃ _ ⦄)`, blocked, and the rest of the spine
-- is postponed and resumed (postponeArgs).
record Number (A : Set) : Set₁ where
  field
    Constraint : Nat → Set
    fromNat : (n : Nat) ⦃ _ : Constraint n ⦄ → A
open Number ⦃ ... ⦄ public using (fromNat)
{-# BUILTIN FROMNAT fromNat #-}

record ⊤ : Set where
  instance constructor tt

instance
  NumNat : Number Nat
  NumNat = record { Constraint = λ _ → ⊤ ; fromNat = λ n → n }

Sel : Nat → Set
Sel zero    = Nat
Sel (suc _) = (Nat → Nat) → Nat

postulate K : (n : Nat) → Sel n

size : T → Nat
size leaf     = 0
size (node g) = K 1 (comp size (λ _ → node g))
