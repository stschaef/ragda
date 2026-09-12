-- A *record* argument under `--without-K`.
--
-- `isDataOrRecordType` answers `Just` for both `Datatype{}` and `Record{}`.  A
-- port that only looked for `Datatype` would mask this argument and
-- over-reject.  The recursion descends through the record's field, so the
-- mask has to be `False` for the criterion to see anything at all.
{-# OPTIONS --without-K #-}
module AccRecordArgNoK where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record Box : Set where
  constructor box
  field unbox : Nat
open Box

drain : Box → Nat
drain (box zero)    = zero
drain (box (suc n)) = drain (box n)
