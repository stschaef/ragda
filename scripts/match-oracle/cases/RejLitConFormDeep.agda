module RejLitConFormDeep where
-- RejLitConForm with the `suc n` clause matching on the second argument too:
-- the literal branch fails one level deeper and must backtrack into the
-- constructor form (`g (suc n) true = false`), not the catch-all.
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

g : Nat → Bool → Bool
g 1 false = true
g (suc n) true = false
g n b = true

t : g 1 true ≡ true
t = refl
