-- `with p ← e` (Rules/Def.hs invertEqnRHS): one generated with-clause.
module AccInvertRecord where
open import InvBase
second : Pair Nat Nat → Nat
second p with (a , b) ← p = b
t : second (one , two) ≡ two
t = refl
