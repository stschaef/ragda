-- Data.List.Relation.Binary.Suffix.Heterogeneous's shape: a view constructor.
module AccInvertView where
open import InvBase
g : Nat → Nat
g n with mk m ← view n = suc m
t : g two ≡ three
t = refl
