module AccWithAnonModuleSet where
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

module _ (A : Set) (_ : A) (a b : A) where
  test : A
  test with zero
  ... | _ = b

  chk : test ≡ b
  chk = refl
