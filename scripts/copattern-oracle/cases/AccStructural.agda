-- `test/Succeed/Issue1680`, minus its `--without-K`: structural recursion
-- *through* a copattern.
--
-- The row that separates "the left-hand side checks" from "the definition is
-- usable".  `zero .fun (S n) = zero .fun n` descends on an argument that comes
-- *after* the projection slot, so the termination checker has to look past the
-- projection to find it.
--
-- # Why the `--without-K` pragma is off here, and what that costs
--
-- With `{-# OPTIONS --without-K #-}` — i.e. the corpus file as written — this
-- same definition is refused.  `argument_masks_for_path` has no `getDefType`,
-- so it masks every argument from the projection slot onwards; every consumer
-- then answers `Order::Unknown`, there is no descent, and the verdict is
-- `[TerminationIssue]`.  That is the *safe* direction for a mask (see
-- `scripts/term-mask-oracle.sh`'s header), and it is the same gap
-- `RejCopatternNoK` names there.  Dropping the pragma here keeps this row
-- about the copattern and not about the masks; `Succeed/Issue1680`,
-- `Succeed/Issue4142` and `Succeed/Issue7181` are the corpus cases that carry
-- the mask gap's cost.
-- `Succeed/Issue1680` without `--without-K`: structural recursion through a
-- copattern.
module AccStructural where

data Nat : Set where
  Z : Nat
  S : Nat → Nat

record Nat2Nat : Set where
  field fun : Nat → Nat
open Nat2Nat

zero : Nat2Nat
zero .fun Z     = Z
zero .fun (S n) = zero .fun n
