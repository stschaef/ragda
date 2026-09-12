-- `telViewPath` **reduces**, and this is the case that pins it.
--
-- `f`'s second argument is declared at type `F d`, whose *head* is a `Def` for
-- a `Function{}` — neither `Datatype` nor `Record`.  Classify it there and it
-- is masked, the descent on `c y` disappears, and this terminating program is
-- rejected.  Upstream does not classify it there: `checkArgumentTypes` runs
-- `telViewPath` on the domain first, which reduces `F d` to `D`, and `D` *is*
-- a data type, so the argument is **not** masked and `agda` accepts.
--
-- This row was written expecting the opposite and the oracle disproved it:
-- `agda` 2.9.0 exits 0.  It is kept, renamed, because that is exactly the
-- regression guard worth having — a port that used the non-reducing
-- `telescope::tele_view` instead of `coverage::split::pi_view` passes every
-- `Rej*` row in this suite and fails only here.
--
-- The moral, which generalises past this file: "is it of data or record type"
-- is a question about the *reduced* type, and being conservative about
-- reduction is not the same as being conservative about the mask.
{-# OPTIONS --without-K #-}
module AccReducingFamilyNoK where

data D : Set where
  nil : D
  c   : D → D

F : D → Set
F _ = D

f : (d : D) → F d → D
f d nil   = d
f d (c y) = f d y
