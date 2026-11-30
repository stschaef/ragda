module AccWithWhereWildRefined where
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

f : Nat → Nat → Nat → Nat → Nat
f _ a b c = 0
  where
    g : a ≡ b → Nat
    g refl with suc a
    ... | _ = 0
      where
        chk : b ≡ a
        chk = refl
