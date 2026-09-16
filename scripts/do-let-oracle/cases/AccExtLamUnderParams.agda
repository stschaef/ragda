-- An extended lambda under BOTH a module parameter and a clause's pattern
-- variables.
--
-- This is the row for the deviation `checkExtendedLambda` rests on.  The
-- generated auxiliary definition's type is abstracted over
-- `getContextTelescope`, which inside `Sec` is `(u : Tag)` from the section
-- PLUS `t` and `q` from `test`'s left-hand side -- not just the module
-- parameters, which is all a user-written definition is allowed
-- (`Rules/Def.hs`'s `checkFunDef` refuses anything else outright, in as many
-- words).  The single use site supplies all of them as `getContextArgs`, and
-- this row says the two agree: get the count or the order wrong and the de
-- Bruijn indices are off by the section's size, which shows up as the WRONG
-- VARIABLE being read rather than as an error.
--
-- `first x y = x` is the discriminator, because it is asymmetric: the
-- lambda's `outer` clause returns `first u q`, which is the section parameter
-- `inner`; a port that mixed `u` up with the pattern variable `q` returns
-- `outer` instead, and both readings are well-typed `Tag`s.  Its twin
-- `RejExtLamUnderParams` asserts the other value and must be rejected.
--
-- The lambda goes through `ap` rather than being applied directly.  Applied
-- directly its type is a metavariable, and `agda` 2.9.0 itself gives up with
-- `[UnsolvedConstraints]` (measured) -- which is the case upstream's
-- `ifBlocked t` postpones and this port refuses, i.e. not the question this
-- row is asking.
module AccExtLamUnderParams where

open import Agda.Builtin.Equality

data Tag : Set where
  outer inner : Tag

first : Tag → Tag → Tag
first x y = x

ap : (Tag → Tag) → Tag → Tag
ap f x = f x

module Sec (u : Tag) where
  test : Tag → Tag → Tag
  test t q = ap (λ where
                    outer → first u q
                    inner → first q u) t

_ : Sec.test inner outer outer ≡ inner
_ = refl

_ : Sec.test inner inner outer ≡ outer
_ = refl
