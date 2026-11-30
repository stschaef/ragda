-- issue #3289: a postfix projection in instance braces is not a projection
-- pattern (`IsProjP (Arg a)`).  This exited 0 at 35558e3 with plain `open R`.
module RejPostfixInstBraces where
open import Prelude0

record R : Set where
  field
    x : Nat

open R

f : R
f ⦃ .x ⦄ = zero
