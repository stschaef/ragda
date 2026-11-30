-- A pattern name resolves among constructors and pattern synonyms only
-- (conLikeNameKinds, Scope/Base.hs:508; PatName, ConcreteToAbstract.hs:631):
-- a record field of the same name opened beside the constructor does not
-- make the pattern ambiguous.  stdlib Algebra.Properties.Semiring.Exp
-- (`helper zero n` under `open Semiring S`, whose `zero` is a field).
module AccPatFieldConClash where

open import Agda.Builtin.Equality

module D where
  data Nat : Set where
    zero : Nat
    suc  : Nat → Nat

open D using (Nat)

record R : Set where
  field zero : Nat → Nat

open D

module M (r : R) where
  open R r

  pred : Nat → Nat
  pred zero    = suc (suc D.zero)
  pred (suc n) = n

r : R
r = record { zero = λ n → n }

check₀ : M.pred r D.zero ≡ suc (suc D.zero)
check₀ = refl

check₁ : M.pred r (suc (suc D.zero)) ≡ suc D.zero
check₁ = refl

-- A field alone in a pattern binds a variable.
record S : Set where
  field one : Nat

module N (s : S) where
  open S s

  id′ : Nat → Nat
  id′ one = one

s : S
s = record { one = D.zero }

check₂ : N.id′ s (suc D.zero) ≡ suc D.zero
check₂ = refl
