module AccWithWherePatWild where
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

f : Nat → Nat → Nat → Nat
f _ a b = g
  where
    g : Nat
    g with suc a
    ... | _ = b

    chk : g ≡ b
    chk = refl
