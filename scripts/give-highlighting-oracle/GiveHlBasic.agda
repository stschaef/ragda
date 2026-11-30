-- Literal gives at NonInteractive: the token and name highlighting
-- `give_gen` prints (bound variables, constructors, an operator, a
-- parenthesised give, a new hole, a lambda's symbols).
module GiveHlBasic where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : {n : Nat} → A → Vec A n → Vec A (suc n)

plus : Nat → Nat → Nat
plus m n = {!!}

two : Nat
two = {!!}

v : Vec Nat (suc zero)
v = {!!}

h : Nat → Nat
h = {!!}

k : Nat
k = {!!}

id : Nat → Nat
id = {!!}
