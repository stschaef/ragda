module RejTacticLetArg where

open import Agda.Builtin.List
open import Agda.Builtin.Unit
open import Agda.Builtin.Reflection

postulate
  A : Set
  K : Set → Set
  a : A

module M (x : A) where
  postulate instance inst : K A

-- Solve the hole by the one instance candidate in scope; fail if there is none.
tac : Term → TC ⊤
tac h@(meta m _) = bindTC (getInstances m) λ where
  (c ∷ []) → unify h c
  _        → typeError []
tac _ = typeError []

postulate
  f    : A → {@(tactic tac) c : K A} → A
  need : {@(tactic tac) c : K A} → A

rej : A
rej = f (let open M a in a)
