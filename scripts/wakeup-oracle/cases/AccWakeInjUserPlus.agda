-- As AccWakeInjPlus with a user-defined _+_ (no BUILTIN): only the
-- end-of-declaration wake is needed.
{-# OPTIONS --cubical #-}
module AccWakeInjUserPlus where

open import Agda.Builtin.Cubical.Path

data ℕ : Set where
  zero : ℕ
  suc : ℕ → ℕ

_+_ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

postulate
  injSuc : {m n : ℕ} → suc m ≡ suc n → m ≡ n

inj-m+ : {m l n : ℕ} → m + l ≡ m + n → l ≡ n
inj-m+ {zero} p = p
inj-m+ {suc m} p = inj-m+ (injSuc p)
