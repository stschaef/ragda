-- `Fail/Issue1944-instance`'s accepted half: `open Testable {{...}}` and
-- `open Testable` make `test` ambiguous between the field and a module
-- copy of it.  Both survive with the same original projection, so upstream
-- takes the first; both project to the same term, so the pick cannot
-- matter.  `T` makes exit 0 mean `test dict x` reduced through the field.
module AccProjInstanceCopy where

data Bool : Set where
  true false : Bool

data Empty : Set where

record Unit : Set where
  constructor unit

T : Bool → Set
T true  = Unit
T false = Empty

record Testable (A : Set) : Set where
  field
    test : A → Bool
open Testable {{...}}
open Testable

mytest : ∀ {A} → Testable A → A → Bool
mytest dict = test dict

d : Testable Bool
d = record { test = λ b → b }

ok : T (mytest d true)
ok = unit
