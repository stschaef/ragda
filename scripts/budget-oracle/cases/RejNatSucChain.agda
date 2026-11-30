module RejNatSucChain where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- AccNatSucChain stating the wrong value.
builtin : Nat → Nat → Nat
builtin k n = k + n - k

test : ∀ n → builtin 50000 n ≡ suc n
test n = refl
