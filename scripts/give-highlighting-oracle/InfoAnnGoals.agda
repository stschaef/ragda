-- The info buffers' text properties: goal listings, goal type and
-- context, inferred types and normal forms (bound and defined names,
-- constructors, an operator, numbers, a record field, symbols).
module InfoAnnGoals where

open import Agda.Builtin.Nat

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : {n : Nat} → A → Vec A n → Vec A (suc n)

record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

open Pair

swap : {A B : Set} → Pair A B → Pair B A
swap p = {!!}

app : {A : Set} {n : Nat} → Vec A n → Vec A (suc n) → Nat
app xs ys = {!!}

k : (f : Nat → Nat) → Nat
k f = {!!}
