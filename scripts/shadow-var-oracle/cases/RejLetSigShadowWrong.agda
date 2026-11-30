module RejLetSigShadowWrong where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

k : Nat → Nat
k x = let x : Nat
          x = suc x
      in x

check : k zero ≡ zero
check = refl
