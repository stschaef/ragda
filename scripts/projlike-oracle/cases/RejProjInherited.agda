module RejProjInherited where
open import Agda.Builtin.Bool

data Empty : Set where
record Unit : Set where
T : Bool → Set
T true  = Unit
T false = Empty

-- Twin of AccProjInherited: the inner R's f is false.
record R : Set where
  field f : Bool

record S : Set where
  field
    r : R
    g : Bool
  open R r public

open R
open S

s : S
s = record { r = record { f = false } ; g = true }

ok : T (s .f)
ok = _
