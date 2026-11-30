module RejInstGeneralizeAmbig where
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
instance
  i3 : {n : Nat} → C
  i3 {n} = record { v = n }
t : Nat
t = v
