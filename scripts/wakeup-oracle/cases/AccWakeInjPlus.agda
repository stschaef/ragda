-- Cubical.Data.Nat.Properties' inj-m+.  The recursive call's implicit m is
-- found only when the end-of-declaration wakeupConstraints_ retries
-- `_m + n = m + n` (blocked on _m) and useInjectivity inverts the builtin
-- _+_ (its inverse kept as primInv through BUILTIN NATPLUS).
{-# OPTIONS --cubical #-}
module AccWakeInjPlus where

open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat renaming (Nat to ℕ)

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f p i = f (p i)

predℕ : ℕ → ℕ
predℕ zero = zero
predℕ (suc n) = n

injSuc : {m n : ℕ} → suc m ≡ suc n → m ≡ n
injSuc p = cong predℕ p

inj-m+ : {m l n : ℕ} → m + l ≡ m + n → l ≡ n
inj-m+ {zero} p = p
inj-m+ {suc m} p = inj-m+ (injSuc p)
