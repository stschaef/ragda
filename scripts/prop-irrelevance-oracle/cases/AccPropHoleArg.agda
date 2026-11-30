{-# OPTIONS --prop #-}
-- A written `_` in argument position at a Prop type is an irrelevant meta
-- (checkNamedArg's checkU, Rules/Term.hs:1876: newMetaArg's irrelevantIfProp,
-- Implicit.hs:176-179), so compareIrrelevant mines its solution from the
-- family's index: at a postulated family and at a data type's index.
-- (ccl's CBPV syntax: `λ i → ı _ , [⊤η] M i`.)
module AccPropHoleArg where

open import Agda.Builtin.Sigma

data V : Set where
  vl vr : V

record ⊤ : Prop where
  constructor tt

data ⊥ : Prop where

≤V : V → V → Prop
≤V vl v = ⊤
≤V vr vr = ⊤
≤V vr vl = ⊥

≤r : ∀ v → ≤V v vr
≤r vl = tt
≤r vr = tt

record PT (P : Prop) : Set where
  constructor ı
  field
    pf : P

postulate
  Tm : ∀ {k} → ≤V k vr → Set

Tot : V → Set
Tot k = Σ (PT (≤V k vr)) (λ p → Tm (PT.pf p))

test : ∀ {k} (M : Tm (≤r k)) → Tot k
test M = ı _ , M

data Tm2 : ∀ {k} → ≤V k vr → Set where
  top : ∀ {k} → Tm2 (≤r k)

Tot2 : V → Set
Tot2 k = Σ (PT (≤V k vr)) (λ p → Tm2 (PT.pf p))

test2 : ∀ {k} (M : Tm2 (≤r k)) → Tot2 k
test2 M = ı _ , M
