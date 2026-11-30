{-# OPTIONS --hidden-argument-puns #-}
module RejPunNamed where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- `{n}` is the pun `{n = n}`: it binds the argument NAMED n, the second.
f : {m n : Nat} → Nat
f {n} = n

test : f {1} {2} ≡ 1
test = refl
