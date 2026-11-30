module RejTacticGroupRaise where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

sucOf : Nat → Term → TC ⊤
sucOf m hole = bindTC (quoteTC (suc m)) (unify hole)

k : (m : Nat) {@(tactic sucOf m) a b : Nat} → Nat
k m {a} {b} = b

-- What an unraised tactic would compute for `b`: `sucOf a = 5`.
_ : k 3 ≡ 5
_ = refl
