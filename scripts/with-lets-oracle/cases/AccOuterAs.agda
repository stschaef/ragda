module AccOuterAs where

open import WLBase

-- An as-pattern of the enclosing clause, used by a with-clause of a `where`
-- function (stdlib Data.Digit's `toDigits base@(suc (suc k)) n`).  k, n and
-- m all have type Nat, so a binding read at the wrong de Bruijn index is
-- still well typed: the equations below are what pin it.
f : Nat → Nat → Nat
f zero n = n
f base@(suc k) n = helper n
  where
  helper : Nat → Nat
  helper m with zero
  ... | zero  = base
  ... | suc x = x

neutral : (k n : Nat) → f (suc k) n ≡ suc k
neutral k n = refl

closed : f 5 2 ≡ 5
closed = refl

-- The with-expression and the other branch mention the clause's variables.
g : Nat → Nat → Nat
g zero n = n
g base@(suc k) n = helper n
  where
  helper : Nat → Nat
  helper m with m + m
  ... | zero  = base
  ... | suc x = x + base

g₀ : g 5 0 ≡ 5
g₀ = refl

g₁ : g 5 2 ≡ 8
g₁ = refl
