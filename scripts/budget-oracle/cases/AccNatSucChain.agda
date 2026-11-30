module AccNatSucChain where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- `k + n - k` for a neutral `n` is linear in `k` (Succeed/AgdaAbstractMachine):
-- `50000 + n` is `suc^50000 n`, built once, and each step of `_-_` takes one
-- `suc` off a value.  The port re-reduced the rest of the chain at every step
-- (reduceNat on a decoded `suc` term), 519 s where agda takes 0.4 s.
builtin : Nat → Nat → Nat
builtin k n = k + n - k

test : ∀ n → builtin 50000 n ≡ n
test n = refl
