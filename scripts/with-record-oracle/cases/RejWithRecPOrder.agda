module RejWithRecPOrder where
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
record P : Set where
  constructor _,_
  field
    fst : Nat
    snd : Bool
record Q : Set where
  constructor _&_
  field
    fst : Nat
    snd : Nat
data D : Set where
  c : Nat → D
g : Q → Nat
g record { fst = a ; snd = b } with true
g record { snd = a ; fst = b } | true = a
g record { snd = a ; fst = b } | false = b
_ : g (1 & 2) ≡ 1
_ = refl
