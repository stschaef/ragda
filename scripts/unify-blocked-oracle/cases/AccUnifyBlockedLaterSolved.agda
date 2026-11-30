module AccUnifyBlockedLaterSolved where

open import Agda.Builtin.Equality

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Vec : Nat → Set where
  []  : Vec zero
  _∷_ : ∀ {n} → Nat → Vec n → Vec (suc n)

-- The index is a meta when the clause is checked: `suc n ≟ _` is blocked,
-- so the definition is postponed (CheckFunDef) until `fix` solves the meta.
mutual
  f : Vec _ → Nat
  f (x ∷ []) = x

  fix : Vec (suc zero) → Nat
  fix = f

test : f (suc zero ∷ []) ≡ suc zero
test = refl
