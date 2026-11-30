module RejFreshSectionBlock where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.String

_>>=_ = bindTC

first : {A : Set} → A → A → A
first x _ = x

-- Blocks until the hole's type is known, then declares in the fresh section
-- (the woken re-run keeps it) a definition whose body is the clause
-- variable `a`.
macro
  waitDecl : Term → TC ⊤
  waitDecl hole = inferType hole >>= λ where
    (meta m _) → blockOnMeta m
    ty →
      freshName "w" >>= λ n →
      declareDef (arg (arg-info visible (modality relevant quantity-ω)) n) ty >>= λ _ →
      defineFun n (clause [] [] (var 0 []) ∷ []) >>= λ _ →
      unify hole (def n [])

f : (a : Nat) → Nat
f a = first waitDecl 7

t : f 3 ≡ 7
t = refl
