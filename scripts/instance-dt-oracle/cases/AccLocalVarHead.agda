module AccLocalVarHead where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record C (A : Set) : Set where
  field val : Nat
open C {{...}}
module M (X Y : Set) where
  instance
    cx : C X
    cx = record { val = 3 }
  ok : val {X} ≡ 3
  ok = refl
