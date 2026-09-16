-- Issue #279's shape, and the **only** row in this suite that reaches
-- `disambiguateByArgs` (`Rules/Application.hs:1213`, upstream's stage 3).
--
-- The two alternatives are module copies of one constructor, so stage 2 — which
-- reads the data type off `conSrcCon` — keeps both, and the target type says
-- nothing more.  What settles it is the *argument*: `visibleVarArgs` only looks
-- at arguments that are `A.Var`s or `A.Def`s, so `b` and `n` below are written
-- as top-level definitions rather than as `true`/`zero`.  Written as
-- constructor applications the skeleton is `[Nothing]`, `match` succeeds for
-- both, and `agda` 2.9.0 itself reports
-- `CantResolveOverloadedConstructorsTargetingSameDatatype` — that is
-- `RejCopyAmbigArgs`, the twin of this file, which differs from it only in
-- whether the argument is named.
--
-- This port refuses both (the copy guard fires before stage 3 would), so the
-- expected verdict here is OVER-REJECT, not PASS.  The row is here to say which
-- refusal costs what, and to fail loudly if the guard is removed without stage
-- 3 arriving.
module AccCopyByArgs where

data Bool : Set where
  true false : Bool

data Nat : Set where
  zero : Nat

module Param (A : Set) where
  data Box : Set where
    box : A → Box

module P1 = Param Bool
module P2 = Param Nat

open P1
open P2

b : Bool
b = true

n : Nat
n = zero

ok1 : P1.Box
ok1 = box b

ok2 : P2.Box
ok2 = box n
