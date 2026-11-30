-- A top-level copy made inside an open mutual block (f is declared, not yet
-- defined): the copy joins f's block, and its clause hides the call.
-- agda: [TerminationIssue].
module RejTopOpenLoop where
open import Prelude0

module M (h : Nat → Nat) where
  g : Nat → Nat
  g n = h n

f : Nat → Nat
open M f
f n = g n
