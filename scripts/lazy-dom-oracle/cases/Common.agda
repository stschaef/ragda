module Common where

open import Agda.Builtin.Bool public
open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

data ⊥ : Set where

record ⊤ : Set where
  constructor tt

T : Bool → Set
T true  = ⊤
T false = ⊥

-- A Pi whose domain mentions the substituted variable.
F : (A : Set) → (A → Set) → Set
F A B = (x : A) → B x

-- Pi types built by recursion, so the machine substitutes domains under
-- an environment.
Fun : Nat → Set → Set
Fun zero    A = A
Fun (suc n) A = A → Fun n A

-- Two domains, each a different variable.
Q : Bool → Bool → Set
Q a b = T a → T b → Nat
