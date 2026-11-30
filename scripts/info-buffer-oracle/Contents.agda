module Contents where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record R (A : Set) : Set where
  field
    fst : A
    snd : Nat

module M (A : Set) (a : A) where
  f : A → A
  f x = a
  g : Nat
  g = zero
  module N where
    h : A
    h = a

test : (n : Nat) → Set
test n = {!!}

module P (B : Set) (b : B) where
  test2 : B
  test2 = {!!}

  test3 : R B → B
  test3 r = {!!}
