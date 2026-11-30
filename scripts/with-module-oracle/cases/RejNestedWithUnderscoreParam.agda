module RejNestedWithUnderscoreParam where
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

module _ (_ : Nat) (a b : Nat) where
  test : Nat
  test with suc a
  ... | _ with suc b
  ...   | _ = a

  chk : test ≡ b
  chk = refl
