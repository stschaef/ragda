module SimplTest where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Bool : Set where
  true false : Bool

_+_ : Nat → Nat → Nat
zero  + m = m
suc n + m = suc (n + m)

id : Nat → Nat
id n = n

f : Bool → Nat
f true = zero
f _    = suc zero

record R : Set where
  coinductive
  field hd : Nat
open R

rep : Nat → R
rep n .hd = suc n

k : Bool → Nat → Nat
k true  = λ n → n
k false = λ n → zero

postulate P : Nat → Set

t1 : (n : Nat) → P (suc zero + n)
t1 n = {!!}

t2 : (n : Nat) → P (id (suc zero + n))
t2 n = {!!}

t3 : (n : Nat) → P (n + zero)
t3 n = {!!}

t4 : P (f false)
t4 = {!!}

t5 : (n : Nat) → P (hd (rep (id n)))
t5 n = {!!}

t6 : (n : Nat) → P (k true (id n))
t6 n = {!!}
