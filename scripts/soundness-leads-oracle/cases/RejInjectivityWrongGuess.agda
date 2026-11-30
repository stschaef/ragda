module RejInjectivityWrongGuess where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Bool
F : Bool → Set
F true = Nat
F false = Bool
-- injectivity: F _b = Nat solves _b := true
x : F _
x = 3
pin : (b : Bool) → F b → Bool
pin b _ = b
check : pin _ x ≡ false
check = refl
