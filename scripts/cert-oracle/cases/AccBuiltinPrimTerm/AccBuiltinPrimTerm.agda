-- `Agda/Builtin/Nat.agda`'s `_+_`, and nothing else: the whole file is a data
-- type and one recursive function that `{-# BUILTIN NATPLUS #-}` then
-- *reclassifies* into a `Defn::Primitive` (`Rules/Builtin.hs`'s `BuiltinPrim`
-- arm).  The termination checker ran on those clauses while the definition was
-- still a `Defn::Function` and answered `Terminates`;
-- `PrimitiveData::terminates` is what says so afterwards.
--
-- Without it the post-pass audit's `termination_ran` counted *nothing* in this
-- signature -- a `Defn::Primitive` matched neither of its arms -- so it
-- declined, and the `Vacuous` route refused the file on the cycle
-- `_+_ -> _+_`.  That is why this row is deliberately free of any other
-- function: `AccBuiltinPrimCover`'s `three` is enough to make the audit answer
-- `Ran` on the strength of a definition that is not the interesting one, which
-- hid the refusal *and* hid a wrong accept.  This file has no such cover.
module AccBuiltinPrimTerm where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat
{-# BUILTIN NATURAL Nat #-}

_+_ : Nat → Nat → Nat
zero  + m = m
suc n + m = suc (n + m)
{-# BUILTIN NATPLUS _+_ #-}
