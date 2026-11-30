-- A copattern clause checked while its target type `P ?n` is blocked on
-- `?n`: the projection `.x` cannot be disambiguated, which is
-- CannotEliminateWithProjection carrying the blocker (notRecord blk,
-- Rules/LHS.hs:1812), and catchIlltypedPatternBlockedOnMeta
-- (Rules/Term.hs:1032) hands it to checkFunDef, which postpones the
-- definition (Rules/Def.hs:129).  `h` then solves `?n := 0` and `f` is
-- checked at `R`.
module AccProjBlockedTarget where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record R : Set where
  field x : Nat
open R

P : Nat → Set
P zero    = R
P (suc _) = Nat

mutual
  f : P _
  f .x = 3

  h : R
  h = f

check : x h ≡ 3
check = refl
