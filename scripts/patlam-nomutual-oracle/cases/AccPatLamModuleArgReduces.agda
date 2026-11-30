module AccPatLamModuleArgReduces where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

module M (f : Nat → Nat) where
  g : Nat → Nat
  g = f

-- The generated definition reduces as written: g (suc zero) is zero.
open M (λ { zero → zero ; (suc n) → n })

t : g (suc zero) ≡ zero
t = refl
