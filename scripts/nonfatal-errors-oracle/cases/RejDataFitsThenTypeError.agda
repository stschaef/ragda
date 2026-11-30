module RejDataFitsThenTypeError where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
data D : Set where
  c : Set → D
-- A hard error in a later declaration: the warning is printed first.
x : Nat
x = true
