module RejInstOpenPublicAmbig where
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
module M where
  instance
    i2 : C
    i2 = record { v = 2 }
module K where
  open M public
open K
t : Nat
t = v
