module AccTacticModuleGroupUnraised where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

tac : Term → TC ⊤
tac hole = unify hole (lit (nat 42))

sucOf : Nat → Term → TC ⊤
sucOf m hole = bindTC (quoteTC (suc m)) (unify hole)

-- One binding group of a module telescope, two names.  The section telescope
-- is the context, whose entries all carry the tactic as checked outside the
-- group (Rules/Term.hs:420-428): for b it is NOT raised past a, so its m
-- reads a.  agda 2.9.0 computes sucOf a = 5; this row pins that.
module G (m : Nat) {@(tactic sucOf m) a b : Nat} where
  gb : Nat
  gb = b

_ : G.gb 3 ≡ 5
_ = refl
