module RejPatLamModuleArgFalse where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

module M (f : Nat → Nat) where
  g : Nat → Nat
  g = f

-- The twin of AccPatLamModuleArgReduces: g zero is zero, not 1.
open M (λ { zero → zero ; (suc n) → n })

t : g zero ≡ 1
t = refl
