{-# OPTIONS --cubical-compatible #-}
-- A constructor's UsableAtModality check is blocked on a meta that a later
-- clause in its mutual block (`_⋯_`) instantiates to another open meta.
-- usableMod must block on the meta `instantiate` ends at
-- (Irrelevance.hs:258); blocking on the instantiated one re-woke the
-- constraint forever and ran out of memory.
-- tag: UnsolvedConstraints
module RejUsableAtModalityChainedMeta where

data Ctx : Set

postulate
  Ty : Ctx → Set

data Ctx where
  _·_ : (Γ : Ctx) → Ty {!!} → Ctx

F : Ctx → Set

infix 7 _·_
data Xtc (Γ : Ctx) : Set where
  _·_ : (A : Ty {!!}) → Xtc {!!} → Xtc Γ

infix 6 _⋯_
_⋯_ : (Γ : Ctx) → Xtc Γ → Ctx
Γ ⋯ (A · s) = (Γ · A) ⋯ s

F Γ = Ctx
