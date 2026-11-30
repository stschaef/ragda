module RejInstUnquoteDeclAmbig where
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
unquoteDecl i2 = bindTC (declareDef (arg (arg-info instance′ (modality relevant quantity-ω)) i2) (quoteTerm C)) λ _ → defineFun i2 (clause [] [] (quoteTerm (record { v = 2 })) ∷ [])
t : Nat
t = v
