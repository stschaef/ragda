module RejLambdaDomainStuck where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

F : Bool → Set
F true  = Nat
F false = Bool

g : (b : Bool) → F b → Nat
g b = λ (x : Nat) → x
