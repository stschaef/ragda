module AccWithRecPEllipsis where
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
f : P → Nat
f record { fst = n ; snd = b } with b
... | true = n
... | false = 0
_ : f (3 , true) ≡ 3
_ = refl
