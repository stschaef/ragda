-- As AccEtaListener, but `Unit (suc n)` is Bool: once `one := suc zero` the
-- woken listener finds a non-singleton record and must leave `baz` unsolved.
module RejEtaListenerNonSingleton where

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

record Singleton : Set where

data Bool : Set where
  true false : Bool

data ℕ : Set where
  zero : ℕ
  suc  : (n : ℕ) → ℕ

Unit : ℕ → Set
Unit zero    = Singleton
Unit (suc n) = Bool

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
