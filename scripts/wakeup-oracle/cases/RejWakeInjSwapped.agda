-- ragda-error: UnequalTerms
-- The false twin of AccWakeInjUserPlus: the recursive call's argument has its
-- endpoints swapped, so after _l := n, _n := l the woken constraint
-- `_m + n = m + l` (blocked on _m) is false once _+_ is inverted.  Only the
-- retry can see that.
{-# OPTIONS --cubical #-}
module RejWakeInjSwapped where

open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical

data ℕ : Set where
  zero : ℕ
  suc : ℕ → ℕ

_+_ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

postulate
  injSucSym : {m n : ℕ} → suc m ≡ suc n → n ≡ m

inj-m+ : {m l n : ℕ} → m + l ≡ m + n → n ≡ l
inj-m+ {zero} p = λ i → p (primINeg i)
inj-m+ {suc m} p = inj-m+ (injSucSym p)
