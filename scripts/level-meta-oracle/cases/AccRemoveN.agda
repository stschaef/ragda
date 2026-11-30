module AccRemoveN where
open import Agda.Primitive
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

record ⊤ {ℓ : Level} : Set ℓ where
  constructor tt

data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc  : ∀ {n} → Fin n → Fin (suc n)

pred : Nat → Nat
pred zero = zero
pred (suc n) = n

_×_ : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
A × B = Σ A (λ _ → B)

Levels : Nat → Set
Levels zero    = ⊤
Levels (suc n) = Level × Levels n

⨆ : ∀ n → Levels n → Level
⨆ zero    _        = lzero
⨆ (suc n) (l , ls) = l ⊔ (⨆ n ls)

Sets : ∀ n (ls : Levels n) → Set (lsuc (⨆ n ls))
Sets zero    _        = ⊤
Sets (suc n) (l , ls) = Set l × Sets n ls

Levelₙ⁻ : ∀ {n} → Levels n → Fin n → Levels (pred n)
Levelₙ⁻               (_ , ls) zero    = ls
Levelₙ⁻ {suc (suc _)} (l , ls) (suc k) = l , Levelₙ⁻ ls k

-- stdlib Data.Product.Nary.NonDependent.Removeₙ: the level of the pair is
-- `lsuc (⨆ n X) == lsuc (⨆ _n _X)`, a neutral atom with metas *inside* it,
-- which equalLevel postpones (Conversion.hs:1801, 1807) until the rest of
-- the comparison solves _n and _X.
Removeₙ : ∀ {n ls} → Sets n ls → ∀ k → Sets (pred n) (Levelₙ⁻ ls k)
Removeₙ               (_ , as) zero    = as
Removeₙ {suc (suc _)} (a , as) (suc k) = a , Removeₙ as k
