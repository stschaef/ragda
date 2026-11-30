module Lib.Fresh where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit

-- `freshName` qualifies the new name with the current module
-- (Reflection.hs tcFreshName), so it needs one in an imported module too.
-- (Only the name: `declareDef` from a macro is not ported.)
macro
  mk : Term → TC ⊤
  mk hole = bindTC (freshName "aux") λ n → unify hole (lit (name n))

x : Name
x = mk
