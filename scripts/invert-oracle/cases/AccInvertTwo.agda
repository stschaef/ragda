-- Two equations in one `with`, then a value check of their order.
module AccInvertTwo where
open import InvBase
f : Pair Nat Nat → Pair Nat Nat → Nat
f p q with (a , b) ← p | (c , d) ← q = a + d
t : f (one , zero) (zero , two) ≡ three
t = refl
