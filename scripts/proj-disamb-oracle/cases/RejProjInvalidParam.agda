-- An explicit parameter that fits none of the record's parameters (an
-- instance argument where the parameter is hidden):
-- `[InvalidProjectionParameter]`, as `Fail/Issue1944-checkParams`.
module RejProjInvalidParam where

data Bool : Set where
  true false : Bool

record R (A : Set) : Set where
  field f : A
open R

record S (A : Set) : Set where
  field f : A
open S

s : S Bool
s = record { f = true }

bad : Bool
bad = f {{A = Bool}} s
