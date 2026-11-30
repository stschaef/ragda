module RejFreshSectionOrderA where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.String

_>>=_ = bindTC

-- Declares `n : Nat` with body `var i` in the fresh section over the
-- clause's context, and answers `def n []`: the section re-applies the whole
-- context, so `var 1` is the first clause variable.
macro
  declVar : Nat → Term → TC ⊤
  declVar i hole =
    freshName "v" >>= λ n →
    declareDef (arg (arg-info visible (modality relevant quantity-ω)) n) (def (quote Nat) []) >>= λ _ →
    defineFun n (clause [] [] (var i []) ∷ []) >>= λ _ →
    unify hole (def n [])

g : (a b : Nat) → Nat
g a b = declVar 1

-- Under a module parameter too: `k` comes first in the section telescope.
module M (k : Nat) where
  h : (n : Nat) → Nat
  h n = declVar 1 - declVar 0

t1 : g 1 2 ≡ 2
t1 = refl

t2 : M.h 10 3 ≡ 7
t2 = refl
