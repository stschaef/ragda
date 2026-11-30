-- `AccPair`'s question in the *postfix* form, `lhs .p = e`.
--
-- The two forms reach `A.ProjP` by different routes: the prefix form through
-- `lhsCoreToSpine`'s `LHSProj`, and this one through the scope checker's
-- issue-#3130 reading of a concrete `.x` whose `x` resolves to a field name.
-- A port that closed one and not the other passes half this suite; this one is
-- the form modern Agda is written in, and the only one available when the
-- field is not in scope unqualified.
module AccPostfix where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record R : Set where
  no-eta-equality
  field
    p : Nat
open R

lhs : R
lhs .p = zero
