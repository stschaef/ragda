-- The pattern binds the components in order: b is the second one.
module RejInvertRecordValue where
open import InvBase
second : Pair Nat Nat → Nat
second p with (a , b) ← p = b
t : second (one , two) ≡ one
t = refl
