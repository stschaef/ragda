{-# OPTIONS --no-termination-check #-}
module AccOptNoTermReduces where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
f : Nat → Nat
f zero    = zero
f (suc n) = f (suc n)
_ : f zero ≡ zero
_ = refl
