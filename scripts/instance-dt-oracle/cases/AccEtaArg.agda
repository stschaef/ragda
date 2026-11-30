module AccEtaArg where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record P : Set where
  constructor _,_
  field fst snd : Nat
open P
postulate q : P
record D (p : P) : Set where
  field val : Nat
open D {{...}}
instance
  d : D (fst q , snd q)
  d = record { val = 7 }
ok : val {q} ≡ 7
ok = refl
