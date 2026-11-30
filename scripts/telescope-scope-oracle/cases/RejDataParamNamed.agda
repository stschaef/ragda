module RejDataParamNamed where

-- AccDataParamNamed with a value of the *first* parameter: binding X to A
-- instead of B turns this into a wrong accept.
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

data D {A B : Set} : Set
data D {B = X} where
  mk : X → D

x : D {A = Nat} {B = Bool}
x = mk zero
