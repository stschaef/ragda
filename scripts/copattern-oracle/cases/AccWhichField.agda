-- The `T true = Unit; T false = Empty` technique, as a *positive* test: it
-- shows WHICH field a copattern clause defined.
--
-- `fst r = true`, so `snd r : T (fst r)` reduces to `T true = Unit` and `unit`
-- fits.  Its twin `RejWhichField` writes `fst r = false` instead, which makes
-- `snd r : Empty` and `boom = snd r` a closed inhabitant of the empty type.
-- Read the two together: a checker that computed the copattern's target from
-- the wrong field, or that failed to substitute `self` into `snd`'s type,
-- passes one of them and fails the other whichever way it is wrong.
--
-- # What this row needs that no other row here does
--
-- `snd`'s type mentions `fst`, so the second clause only type-checks if the
-- *first* is already in the signature.  That is `Rules/Def.hs`'s
-- *"Andreas, 2013-10-27 add clause as soon it is type-checked"*, and
-- `test/Succeed/Issue907` says the same thing in its own comment: "for the
-- second equation to type-check, we need to reduce with the first equation!".
-- Before that landed here this file was `[UnequalTypes]` — a confident wrong
-- answer, not a gap.
--
-- # A standing OVER-REJECT, for a reason outside the copattern machinery
--
-- This row is exit 86 here and 0 under `agda`, and the refusal is
-- `agda-cli::typecheck`'s post-pass audit:
--
--     the post-pass audit could not discharge Termination.TermCheck:
--     the call graph has a cycle (AccWhichField.r -> AccWhichField.r)
--
-- `r`'s stored `clauseType` for the second clause is `T (r .fst)`, which
-- mentions `r`, so the audit's deliberately over-approximating `mentions`
-- walk finds a self-edge and hands the question to `acyclic`, which refuses.
-- Nothing about the left-hand side, the coverage obligation or the
-- termination checker objected: the line before the refusal reads
-- "1 declaration(s) checked and nothing objected".
module AccWhichField where

data Bool : Set where
  true  : Bool
  false : Bool

record Unit : Set where
  constructor unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

record Dep : Set where
  no-eta-equality
  field
    fst : Bool
    snd : T fst
open Dep

r : Dep
fst r = true
snd r = unit
