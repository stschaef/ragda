module ASCommon where

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
infix 4 _≡_

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ
{-# BUILTIN NATURAL ℕ #-}

data Bool : Set where
  true false : Bool

_+_ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

-- A data type (no eta): its arguments are spliced into the spine, in order.
data D : Set where
  mkD : ℕ → ℕ → D

fstD : D → ℕ
fstD (mkD a b) = a

sndD : D → ℕ
sndD (mkD a b) = b

data T : Set where
  t3 : ℕ → Bool → ℕ → T

-- Splits on the spliced arguments, a catch-all taken after them.
pick : T → ℕ → ℕ
pick (t3 a true (suc c)) (suc d) = a + d
pick (t3 a false c) d = c
pick _ d = d

-- The argument after the scrutinee stays in place under the split.
under : ℕ → D → ℕ → ℕ
under k (mkD a b) e = b + e

-- A function value returned by a clause and applied to the rest.
sel : Bool → ℕ → ℕ → ℕ
sel true a b = a
sel false a b = b

app : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
app h = h

-- A partial application as a value, applied later.
twice : (ℕ → ℕ) → ℕ → ℕ
twice h n = h (h n)

-- A record field of function type, projected and applied.
record F : Set where
  constructor mkF
  field fun : ℕ → ℕ
open F public

-- A stuck match keeps its spine: on the postulate `x`, after a split.
postulate x : ℕ

stuck : D → ℕ → ℕ
stuck (mkD a b) zero = a
stuck (mkD a b) (suc n) = b

-- A literal branch with an argument after it.
lit : ℕ → ℕ → ℕ
lit 3 m = m
lit n m = n

-- A closure applied under an environment the heap no longer has right
-- below it: `pick2`'s cells come between `h2`'s and the lambda's.
idN : ℕ → ℕ
idN n = n

pick2 : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
pick2 n f = f

h2 : ℕ → ℕ → ℕ → ℕ
h2 a b = pick2 (idN b) (λ x → a)
