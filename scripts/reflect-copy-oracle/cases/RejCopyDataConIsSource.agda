module RejCopyDataConIsSource where

open import Agda.Builtin.Reflection renaming (bindTC to _>>=_)
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Equality

macro
  conOf : Name → Term → TC ⊤
  conOf x hole = getDefinition x >>= λ where
    (data-type _ (c ∷ _)) → unify hole (lit (name c))
    (record-type c _)     → unify hole (lit (name c))
    _                     → typeError (strErr "bad" ∷ [])

  dataOf : Name → Term → TC ⊤
  dataOf x hole = getDefinition x >>= λ where
    (data-cons d _) → unify hole (lit (name d))
    _               → typeError (strErr "bad" ∷ [])

  fieldOf : Name → Term → TC ⊤
  fieldOf x hole = getDefinition x >>= λ where
    (record-type _ (arg _ f ∷ _)) → unify hole (lit (name f))
    _                             → typeError (strErr "bad" ∷ [])

module Param (A : Set) where
  data Data : Set where
    mkData : A → Data
  record Record : Set where
    constructor mkRecord
    field getField : A

open Param Nat

-- If getDefinition returned the *source* constructor, this refl would hold.
_ : conOf Data ≡ quote Param.mkData
_ = refl
