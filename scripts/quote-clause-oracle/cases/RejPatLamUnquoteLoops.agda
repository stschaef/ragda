module RejPatLamUnquoteLoops where

-- AccPatLamUnquoteTerminates with the recursive call at suc a, which is the
-- lambda's own b: no descent, and the contraction of the data projection
-- must not invent one.  agda: TerminationIssue.
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit

data Fin : Nat → Set where
  fz : (b : Nat)         → Fin (suc b)
  fs : (b : Nat) → Fin b → Fin (suc b)

apply : {A B C : Set} (input : A) (f : A → B) (cont : B → C) → C
apply input f cont = cont (f input)

macro
  id-macro : (b : Nat) → (Fin b → Nat) → Term → TC ⊤
  id-macro b f hole =
    bindTC (quoteTC f) λ f-term →
    unify hole f-term

test : (b : Nat) → Fin b → Nat
test b = id-macro b λ where
  (fz _)   → zero
  (fs a x) → apply (fs a x) (test (suc a)) suc
