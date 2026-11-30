module InvBase where

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

_+_ : Nat → Nat → Nat
zero  + n = n
suc m + n = suc (m + n)

record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

one two three : Nat
one = suc zero
two = suc one
three = suc two

-- A single-constructor view, indexed: matching on mk unifies the index.
data View : Nat → Set where
  mk : (n : Nat) → View n

view : (n : Nat) → View n
view n = mk n
