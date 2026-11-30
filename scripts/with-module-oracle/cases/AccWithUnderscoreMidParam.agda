module AccWithUnderscoreMidParam where
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

module _ {_ : Nat} (a : Nat) (_ : Nat) (b : Nat) where
  test : Nat
  test with suc a
  ... | _ = b

  chk : test ≡ b
  chk = refl
