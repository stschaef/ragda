module AccTreeUnique where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
record C (A : Set) : Set where
  field val : Nat
open C {{...}}
instance
  cn : C Nat
  cn = record { val = 1 }
  cb : C Bool
  cb = record { val = 2 }
ok : val {Nat} ≡ 1
ok = refl
