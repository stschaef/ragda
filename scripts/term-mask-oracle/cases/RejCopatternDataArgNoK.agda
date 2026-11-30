-- `~/agda/test/Succeed/Issue1680.agda`, which the reference `agda` 2.9.0
-- binary REJECTS (`[TerminationIssue]` on `zero` and on `add`), although it
-- sits in `test/Succeed` and although the `~/agda` source tree's
-- `argumentMasksForPath` (`Termination/TermCheck.hs:597-611`) would accept
-- it: that source follows the projection into its field type with
-- `getDefType` and leaves the `Nat` after `.fun` unmasked.  The binary masks
-- every argument after the projection slot (`agda -v term:30` prints
-- `comparing term n to pattern (((S n))) results in ?`), which is what
-- `termination/term_check/masks.rs` does.
--
-- So this is a parity row, not a soundness row in the usual sense: the
-- program terminates, but the reference rejects it, and accepting it is a
-- disagreement with the reference.  The must-fail is porting the source's
-- `(d : path')` branch (it was ported once and taken back for exactly this
-- reason): this row goes WRONG-ACCEPT.  `RejCopatternNoK` is the neighbour
-- whose argument after the projection has type `X`, a variable, and must be
-- masked under either reading.
{-# OPTIONS --without-K #-}
module RejCopatternDataArgNoK where

data Nat : Set where
  Z : Nat
  S : Nat → Nat

record Nat2Nat : Set where
  field fun : Nat → Nat
open Nat2Nat

zero : Nat2Nat
zero .fun Z     = Z
zero .fun (S n) = zero .fun n
