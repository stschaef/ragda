module RejWithRecPMismatch where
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
h : P → Nat
h record { fst = zero ; snd = b } with b
h record { fst = suc n ; snd = b } | _ = n
h record { fst = suc n ; snd = b } = n
