{-# OPTIONS --cubical --prop #-}
-- Issue6060's shape on an indexed HIT: matching at a variable index builds
-- the index equivalence, and the generated transpX clauses would transport
-- the later argument, which lives in Prop: CannotGenerateTransportClause.
module RejIxHITTranspProp where
open import IxHITBase

data P : Prop where
  pp : P

data W : Bool → Set where
  a  : W true
  sq : a ≡ a

g : ∀ {x} → W x → P → Nat
g a _ = 0
g (sq i) _ = 0
