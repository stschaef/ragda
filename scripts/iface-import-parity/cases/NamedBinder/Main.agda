module Main where
-- Named arguments matched by the domain's own name across an interface
-- (application and LHS).  The twins NamedBinderRej{,Lhs} pass the binder
-- name instead, which agda rejects.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Lib

t1 : f {x = 3} ≡ 3
t1 = refl

t2 : g {a = 3} {c = 1} ≡ 2
t2 = refl

k : T
k {x = n} = suc n

t3 : k {x = 1} ≡ 2
t3 = refl
