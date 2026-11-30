module RejWithModuleParam where
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

module _ (a b : Nat) where
  X : Nat
  X = a

  test : X ≡ b
  test with suc b
  ... | _ = refl
