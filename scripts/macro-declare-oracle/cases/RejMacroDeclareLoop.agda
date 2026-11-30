module RejMacroDeclareLoop where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.List

_>>=_ = bindTC
_>>_ : {A B : Set} → TC A → TC B → TC B
m >> k = bindTC m λ _ → k

-- A macro-declared function that loops must not pass the termination
-- checker.
macro
  loopy : Term → TC ⊤
  loopy hole = do
    n ← freshName "loop"
    declareDef (arg (arg-info visible (modality relevant quantity-ω)) n) (def (quote Nat) [])
    defineFun n (clause [] [] (def n []) ∷ [])
    unify hole (def n [])

x : Nat
x = loopy
