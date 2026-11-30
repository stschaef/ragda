-- `agda` 2.9.0 counts a call in an *irrelevant* position: `ExtractCalls
-- Term`'s `DontCare t -> extract t` (`Termination/TermCheck.hs:1217`) and
-- `getDefs`' `DontCare v -> getDefs v` (`Syntax/Internal/Defs.hs:57`).  This
-- file is `[TerminationIssue]` on `h` under `agda`, although the call can
-- never be evaluated.
--
-- It is the evidence for leaving `termination::rec_check`'s open-meta gate
-- condition (M3, "an open meta must be relevant") as it is: the proposal to
-- relax it rested on "upstream's termination checker ignores irrelevant
-- arguments", and it does not.  An irrelevant meta that `agda` solves — and
-- `compareIrrelevant` abandons a failed assignment silently, here and
-- upstream, so "open here" does not imply "open there" — can put a call
-- like this one into `agda`'s graph.
--
-- Must-fail: skip irrelevant arguments in call extraction and this row goes
-- WRONG-ACCEPT.
module RejIrrelevantCall where

open import Agda.Builtin.Nat

K : .Nat → Nat
K _ = 0

h : Nat → Nat
h n = K (h n)
