module AccPatLamUnquoteTerminates where

-- test/Succeed/Issue5922: a pattern-matching lambda that refines its context
-- variable b goes through quoteTC and unify.  The quoted clauses mention b
-- as the data projection suc-0 applied to it; re-checked, b is suc a again
-- and the recursive call's argument suc-0 (suc a) must contract to a
-- (canProject on a data constructor) for the termination checker to see a
-- structural descent.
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
  (fs a x) → apply x (test a) suc
