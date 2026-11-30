module AccInstConAmbig where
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
data D : Set where
  instance mk : D
record E : Set where
  field w : D
instance
  dd : D
  dd = mk
t : D
t = it where
  it : {{d : D}} → D
  it {{d}} = d
