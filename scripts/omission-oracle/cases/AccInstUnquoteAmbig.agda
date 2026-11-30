module AccInstUnquoteAmbig where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.List
record C : Set where
  field v : Nat
open C {{...}}
instance
  i1 : C
  i1 = record { v = 1 }
i2 : C
unquoteDef i2 = defineFun i2 (clause [] [] (quoteTerm (record { v = 2 })) ∷ [])
t : Nat
t = v
