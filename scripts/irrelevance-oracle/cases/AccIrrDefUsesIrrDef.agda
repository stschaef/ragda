-- An irrelevant definition's body is checked with an irrelevant judgement
-- (applyRelevanceToJudgementOnly), so it may use another irrelevant
-- definition (issue #2170).
module AccIrrDefUsesIrrDef where

open import Agda.Builtin.Nat

postulate
  .a : Nat

.b : Nat
b = suc a

.c : Nat → Nat
c zero = b
c (suc n) = c n
