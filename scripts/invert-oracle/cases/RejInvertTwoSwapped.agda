-- Swapping the two equations' scrutinees would make this hold.
module RejInvertTwoSwapped where
open import InvBase
f : Pair Nat Nat → Pair Nat Nat → Nat
f p q with (a , b) ← p | (c , d) ← q = a + d
t : f (one , zero) (zero , two) ≡ zero
t = refl
