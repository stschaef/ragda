-- Fail/Issue1413's shape: the copy's principal argument is an instance
-- binder (addConstant keeps the record value's hiding), so a visible
-- copattern argument is [WrongHidingInProjection].
module RejInstCopyWrongHiding where
open import Prelude0

record Foo (A : Set) : Set where
  field
    foo : A

open Foo {{...}}

instance
  FooBool : Foo Bool
  foo FooBool = true
