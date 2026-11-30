module RejNestedWithWhereModuleParam where
-- Two nested with-functions, each entered under its own paramSub.
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

module _ (a b : Nat) where
  X : Nat
  X = a

  test : Nat
  test with suc b
  ... | _ with suc a
  ...   | _ = 0
    where
      chk : X ≡ b
      chk = refl
