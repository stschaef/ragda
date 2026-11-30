module RejDotAsWrong where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

w : (n : Nat) → Vec Nat n → Nat
w n@.zero [] = n
w n@.(suc m) (_∷_ {m} x xs) = n

check : w (suc zero) (zero ∷ []) ≡ zero
check = refl
