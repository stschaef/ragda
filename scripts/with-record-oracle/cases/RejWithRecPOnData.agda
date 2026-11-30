module RejWithRecPOnData where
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
k : D → Nat
k (c n) with n
k record { } | _ = 0
