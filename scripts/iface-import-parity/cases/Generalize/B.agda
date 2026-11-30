module B where
open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

variable
  A B : Set
  n : Nat

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : A → Vec A n → Vec A (suc n)
infixr 5 _∷_

vmap : (A → B) → Vec A n → Vec B n
vmap f []       = []
vmap f (x ∷ xs) = f x ∷ vmap f xs

record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open Pair public
