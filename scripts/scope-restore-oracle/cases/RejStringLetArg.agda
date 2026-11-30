module RejStringLetArg where

open import Agda.Builtin.List
open import Agda.Builtin.Unit
open import Agda.Builtin.String
open import Agda.Builtin.Reflection

postulate
  A : Set
  K : Set → Set
  a : A

module M (x : A) where
  postulate inst : K A

-- Solve the hole by the name `inst`, resolved in the scope the tactic runs in.
tac : Term → TC ⊤
tac h = bindTC (checkFromStringTC "inst" (def (quote K) (arg (arg-info visible (modality relevant quantity-ω)) (def (quote A) []) ∷ []))) (unify h)

postulate
  f    : A → {@(tactic tac) c : K A} → A
  need : {@(tactic tac) c : K A} → A

rej : A
rej = f (let open M a in a)
