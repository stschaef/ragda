-- tag: ShouldBeRecordPattern
-- `λ (x , y) → x` is checked while its domain is the meta `_A`, so the
-- pattern's split is blocked and the lambda is postponed
-- (catchIlltypedPatternBlockedOnMeta, Rules/Term.hs:1011).  `true` then
-- solves `_A := Bool`, and the resumed lambda must fail: a pair pattern at
-- Bool.  Swallowing the blocked split instead of postponing it would accept.
module RejPatternLambdaDomainSolvedLater where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma

app : {A : Set} → (A → Nat) → A → Nat
app f a = f a

test : Nat
test = app (λ (x , y) → x) true
