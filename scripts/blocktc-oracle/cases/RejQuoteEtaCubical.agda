{-# OPTIONS --cubical #-}
module RejQuoteEtaCubical where
open import BlockTCLib
-- Twin of AccQuoteEtaCubical.
-- The shape of Cubical.Displayed.Record's macro: the implicit `R` is solved
-- to `λ a → Ex a`, which quoteTC eta-contracts to `def Ex []`.  Uncontracted,
-- `normalise` infers the lambda, which under --cubical postpones on a fresh
-- meta (trySeeingIfPath), and the tactic blocks for ever.
postulate
  Ex : Set → Set
  ExEq : (A : Set) → Ex A → Set

module M {R : Set → Set} (eq : (a : Set) → R a → Set) where
  m : Term → TC ⊤
  m hole = bindTC (quoteTC R) normalise >>= λ where
    (def _ []) → unify hole (quoteTerm true)
    (meta x _) → blockOnMeta x
    _ → unify hole (quoteTerm false)

macro
  mac : {R : Set → Set} (eq : (a : Set) → R a → Set) → Term → TC ⊤
  mac eq = M.m eq

t : mac ExEq ≡ false
t = refl
