module RejMacroDeclareClauseVars where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.String

_>>=_ = bindTC
_>>_ : {A B : Set} → TC A → TC B → TC B
m >> k = bindTC m λ _ → k

aux : String → Type → Term → TC Term
aux s ty t = do
  n ← freshName s
  declareDef (arg (arg-info visible (modality relevant quantity-ω)) n) ty
  defineFun n (clause [] [] t ∷ [])
  returnTC (def n [])

-- AccMacroDeclareClauseVars's twin: `f A a b` is `b`, so `≡ a` must fail.
macro
  pick : {A : Set} → A → Term → TC ⊤
  pick {A} b hole = do
    ta ← quoteTC A
    vb ← quoteTC b
    t ← aux "pick" ta vb
    unify hole t

f : (A : Set) (a b : A) → A
f A a b = pick b

q : (A : Set) (a b : A) → f A a b ≡ a
q A a b = refl
