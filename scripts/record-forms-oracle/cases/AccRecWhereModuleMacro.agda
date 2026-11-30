-- `record where` reads field assignments off a module macro's import
-- directive (recordWhereNames' fromImport, ConcreteToAbstract.hs:1099): a
-- named `module M = …` opened later, and a named `open module M = …`.
-- test/Succeed/Issue7838, RecordWhereNamedCopy.
module AccRecWhereModuleMacro where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record X : Set where
  field
    x : Nat
    y : Nat

module Y (n : Nat) where
  a : Nat
  a = n
  y : Nat
  y = suc n

p : X
p = record where
  open module Z = Y 3 renaming (a to x) using (y)

_ : p ≡ record { x = 3 ; y = 4 }
_ = refl

q : X
q = record where
  module Z = Y 7 renaming (a to x) using (y)
  open Z

_ : q ≡ record { x = 7 ; y = 8 }
_ = refl

r : X
r = record where
  module Z = Y 1 using (y)
  open Z
  x = 0

_ : r ≡ record { x = 0 ; y = 2 }
_ = refl
