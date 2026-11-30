module RejWithFunctionSortNoConstraint where
-- Succeed/Issue4570 without --allow-unsolved-metas.  The with-function type
-- of `foo` ends in the hole's sort meta; checkInternal compares its sort
-- with the sort of the same telescope over `Hom ωGr m n` unfolded.  Both
-- are `funSort Set _` upstream (piSort drops a domain the codomain sort
-- does not mention), so no SortCmp is left and the holes come first:
-- [UnsolvedInteractionMetas], not a range-less [UnsolvedConstraints].

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Primitive

record Graph ℓv ℓe : Set (lsuc (ℓv ⊔ ℓe)) where
  field
    Obj : Set ℓv
    Hom : Obj → Obj → Set ℓe

open Graph public

postulate
  t : Nat → Nat → Bool

ωGr : Graph lzero lzero
Obj ωGr = Nat
Hom ωGr m n with t m n
... | true = {!!}
... | false = {!!}

foo : ∀ m n → Hom ωGr m n → {!!}
foo m n f with t m n
... | z = {!!}
