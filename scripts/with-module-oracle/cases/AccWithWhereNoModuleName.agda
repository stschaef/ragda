module AccWithWhereNoModuleName where
-- Control: a with-clause with a `where` block in a parameterised module that
-- uses only the parameters, never a name the module defines, still checks.
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

module _ (a b : Nat) where
  test : Nat
  test with suc b
  ... | _ = 0
    where
      chk : a ≡ a
      chk = refl
