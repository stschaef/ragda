module RejAbsurdLamVsUserAbsurd where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data ⊥ : Set where

-- A user-written absurd clause has no body either, but it is not named
-- `.absurdlambda`, so `bothAbsurd` is False (Conversion.hs:2367).
f : ⊥ → Nat
f = λ ()

g : ⊥ → Nat
g ()

p : f ≡ g
p = refl
