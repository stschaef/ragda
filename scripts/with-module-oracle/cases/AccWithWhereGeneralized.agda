module AccWithWhereGeneralized where
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

private variable A : Set

f : A → Nat → Nat → Nat
f x a b = g
  where
    g : Nat
    g with suc a
    ... | _ = b

    chk : g ≡ b
    chk = refl
