-- `baz = _` at a record whose field type `Unit one` is blocked on the meta
-- `one`: whether the record is a singleton is not known yet, so the
-- eta-expansion waits (`waitFor`, an EtaExpand listener on `one`) and runs
-- once `force` solves `one := suc zero`.  (Succeed/HereditarilySingletonRecord.)
module AccEtaListener where

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

record Singleton : Set where

data ℕ : Set where
  zero : ℕ
  suc  : (n : ℕ) → ℕ

Unit : ℕ → Set
Unit zero    = Singleton
Unit (suc n) = Unit n

mutual
  one : ℕ
  one = _

  record R : Set where
    eta-equality
    field
      singleton : Unit one

  baz : R
  baz = _

  force : one ≡ suc zero
  force = refl
