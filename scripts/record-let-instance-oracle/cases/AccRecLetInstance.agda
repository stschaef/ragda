-- `instance i = r` before a field is a `let` in the record's constructor
-- telescope (`recordConstructorType`'s `mkLet`), and a let-bound instance
-- is a candidate for the instance goals of the later field types
-- (`InstanceArguments.hs:165`, "get let bindings").  `test/Succeed/Issue2117`
-- and `Cubical.Algebra.CommAlgebra.Base`'s `CommAlgebraStr`.  The values pin
-- which `R` the field type's `A` resolved to.
module AccRecLetInstance where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record R : Set₁ where
  field
    A : Set

open R {{...}}

record S (r : R) : Set where
  instance i = r
  field f : A

-- The anonymous, typed form.
record S' (r : R) : Set where
  instance
    _ : R
    _ = r
  field
    f : A
    g : A → A

rb : R
rb = record { A = Bool }

s : S rb
s = record { f = true }

s' : S' rb
s' = record { f = false ; g = λ b → b }

t : S.f s ≡ true
t = refl
