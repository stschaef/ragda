module RejTacticModuleGroupRaised where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

tac : Term → TC ⊤
tac hole = unify hole (lit (nat 42))

sucOf : Nat → Term → TC ⊤
sucOf m hole = bindTC (quoteTC (suc m)) (unify hole)

module G (m : Nat) {@(tactic sucOf m) a b : Nat} where
  gb : Nat
  gb = b

-- What a raised tactic would compute for b, sucOf m = 4, which agda 2.9.0
-- does not.
_ : G.gb 3 ≡ 4
_ = refl
