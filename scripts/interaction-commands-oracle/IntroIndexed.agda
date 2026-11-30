open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

data Fin : Nat → Set where
  fz : ∀ {n} → Fin (suc n)
  fs : ∀ {n} → Fin n → Fin (suc n)

data Even : Nat → Set where
  ez : Even zero
  ess : ∀ {n} → Even n → Even (suc (suc n))

t1 : Vec Nat zero
t1 = {!!}

t2 : Vec Nat 3
t2 = {!!}

t3 : Fin 0
t3 = {!!}

t4 : Fin 2
t4 = {!!}

t5 : (x y : Nat) → x ≡ y
t5 x y = {!!}

t6 : (x : Nat) → x ≡ x
t6 x = {!!}

t7 : Even 3
t7 = {!!}

t8 : (n : Nat) → Even (suc (suc n))
t8 n = {!!}

t9 : (n : Nat) → Vec Nat n
t9 n = {!!}

t10 : {n : Nat} → Fin (suc n)
t10 = {!!}

t11 : 3 ≡ 3
t11 = {!!}

t12 : 3 ≡ 4
t12 = {!!}
