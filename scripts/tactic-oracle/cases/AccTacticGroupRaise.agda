module AccTacticGroupRaise where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

sucOf : Nat → Term → TC ⊤
sucOf m hole = bindTC (quoteTC (suc m)) (unify hole)

-- One binding group, two names: the tactic mentions `m`, and for `b` it has
-- to be raised past `a` (`setTacRewTel (raise 1 tac)`).
k : (m : Nat) {@(tactic sucOf m) a b : Nat} → Nat
k m {a} {b} = b

_ : k 3 ≡ 4
_ = refl
