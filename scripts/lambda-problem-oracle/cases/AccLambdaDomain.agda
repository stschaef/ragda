module AccLambdaDomain where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

F : Bool → Set
F true  = Nat
F false = Bool

g : F true → Nat
g = λ (x : Nat) → x
