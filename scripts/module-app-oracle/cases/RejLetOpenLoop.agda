-- A non-terminating definition through a let-copy: the copy's clause
-- `g = M.g f` hides the recursive call in the module argument.
-- agda: [TerminationIssue], problematic call `f` in `M f`.
module RejLetOpenLoop where
open import Prelude0

module M (h : Nat → Nat) where
  g : Nat → Nat
  g n = h n

f : Nat → Nat
f n = let open M f in g n
