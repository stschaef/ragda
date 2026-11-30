-- Without the `instance` definition the only candidate is the instance
-- parameter `q`, and the same record is accepted: what
-- RejRecLetInstanceAmbig differs from.
module AccRecLetInstanceParam where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record R : Set₁ where
  field
    A : Set

open R {{...}}

record S (r : R) {{q : R}} : Set where
  field f : A

rb rn : R
rb = record { A = Bool }
rn = record { A = Bool → Bool }

s : S rn {{rb}}
s = record { f = true }
