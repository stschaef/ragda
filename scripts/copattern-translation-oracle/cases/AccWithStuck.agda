-- `with dup x` abstracts the stuck application out of the goal.
module AccWithStuck where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_

dup : Nat → Nat × Nat
dup x = record { fst = x ; snd = x }

w : (x : Nat) → fst (dup x) ≡ x
w x with dup x
... | p = refl
