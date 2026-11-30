{-# OPTIONS --auto-inline #-}
-- Shared definitions for the alias-inline-oracle rows.
--
-- `headIs n q` is `true` when the body of the single clause of `n` is an
-- application headed by `q`: i.e. whether a `where` helper was inlined into
-- `n` at elaboration (`unfoldInlined`), which `--auto-inline` decides by
-- `funInline`, which upstream's `checkAlias` never sets.
module AliasInlineBase where

open import Agda.Builtin.Reflection public
open import Agda.Builtin.List public
open import Agda.Builtin.Equality public
open import Agda.Builtin.Unit public
open import Agda.Builtin.Nat public
open import Agda.Builtin.Bool public

record Wrap (A : Set) : Set₁ where
  field
    ⟨_⟩ : A → Set
open Wrap {{...}} public

instance
  wrapNat : Wrap Nat
  wrapNat = record { ⟨_⟩ = λ _ → Nat }

g : Nat → Nat
g x = x

private
  isQ : Name → Term → Bool
  isQ q (def h _) = primQNameEquality h q
  isQ q _ = false

  bodyHead : Name → List Clause → Bool
  bodyHead q (clause _ _ b ∷ []) = isQ q b
  bodyHead q _ = false

macro
  headIs : Name → Name → Term → TC ⊤
  headIs n q hole =
    bindTC (getDefinition n) λ where
      (function cs) → unify hole (if bodyHead q cs then con (quote true) [] else con (quote false) [])
      _ → unify hole (con (quote false) [])
    where
    if_then_else_ : {A : Set} → Bool → A → A → A
    if true then x else y = x
    if false then x else y = y
