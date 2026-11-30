module AccDataParamNamed where

-- test/Succeed/Issue1886's shape: a named parameter at the definition site
-- binds the signature's parameter of that name, skipping earlier hidden ones.
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

data D {A B : Set} : Set
data D {B = X} where
  mk : X → D

x : D {A = Nat} {B = Bool}
x = mk true
