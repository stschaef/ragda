{-# OPTIONS --lossy-unification -WnoUnsupportedIndexedMatch #-}
open import Cubical.Foundations.Prelude
import Cubical.Data.Equality as Eq
open import Cubical.Data.Bool using (Bool ; true ; false)
module QsShuffled32 where

open import Cubical.Data.List using (List ; [] ; _∷_)
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; isSetℕ)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)

le : ℕ → ℕ → Bool
le zero _ = true
le (suc m) zero = false
le (suc m) (suc n) = le m n

leTotal : (x y : ℕ) → le x y Eq.≡ false → le y x Eq.≡ true
leTotal zero y ()
leTotal (suc x) zero p = Eq.refl
leTotal (suc x) (suc y) p = leTotal x y p

leTrans : (x y z : ℕ) → le x y Eq.≡ true → le y z Eq.≡ true → le x z Eq.≡ true
leTrans zero y z p q = Eq.refl
leTrans (suc x) zero z () q
leTrans (suc x) (suc y) zero p ()
leTrans (suc x) (suc y) (suc z) p q = leTrans x y z p q

open import Theory.Type.SemanticAction.Suite using (Row ; passes ; _↦_)

open import Theory.Instances.Bags.Base ℕ
open import Theory.Instances.Bags.Sequence ℕ
open import Theory.Instances.Bags.Sorted.Base ℕ le
open import Theory.Instances.Bags.Sorted.Fold ℕ isSetℕ le
open import Theory.Instances.Bags.Sequence.Fold ℕ isSetℕ using (_++ᵍ_)
open import Theory.Instances.Bags.Quicksort.Base ℕ isSetℕ le leTotal leTrans

sort : {m : Bag} → Seq m → List ℕ
sort {m} s = elementsg m (quicksort m s)

-- `Seq` is indexed by the bag it arranges, so a suite's inputs do not share
-- one type and `_at_` cannot be used directly; this applies `sort` at the
-- row instead, and `passes` then discharges the suite with one `refl`.
infix 6 _·↦_
_·↦_ : {m : Bag} → Seq m → List ℕ → Row (List ℕ)
s ·↦ expected = sort s ↦ expected

shuffled32 : passes
  ( ( 29 ∷ᵍ 10 ∷ᵍ 20 ∷ᵍ 11 ∷ᵍ 30 ∷ᵍ  6 ∷ᵍ  8 ∷ᵍ 23 ∷ᵍ
       1 ∷ᵍ 15 ∷ᵍ  9 ∷ᵍ 16 ∷ᵍ 24 ∷ᵍ 25 ∷ᵍ 22 ∷ᵍ 14 ∷ᵍ
      26 ∷ᵍ 28 ∷ᵍ  7 ∷ᵍ 17 ∷ᵍ 27 ∷ᵍ 19 ∷ᵍ 12 ∷ᵍ  4 ∷ᵍ
      18 ∷ᵍ  3 ∷ᵍ  2 ∷ᵍ 32 ∷ᵍ 13 ∷ᵍ  5 ∷ᵍ 31 ∷ᵍ 21 ∷ᵍ []ᵍ)
      ·↦ ( 1 ∷  2 ∷  3 ∷  4 ∷  5 ∷  6 ∷  7 ∷  8 ∷  9 ∷ 10 ∷ 11 ∷
          12 ∷ 13 ∷ 14 ∷ 15 ∷ 16 ∷ 17 ∷ 18 ∷ 19 ∷ 20 ∷ 21 ∷ 22 ∷
          23 ∷ 24 ∷ 25 ∷ 26 ∷ 27 ∷ 28 ∷ 29 ∷ 30 ∷ 31 ∷ 32 ∷ [])
  ∷ [])
shuffled32 = refl

