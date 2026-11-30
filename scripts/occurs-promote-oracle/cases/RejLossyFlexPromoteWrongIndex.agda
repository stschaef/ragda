{-# OPTIONS --lossy-unification #-}
-- The promoted meta is still solved by unification: `f r0` forces it to
-- `zero`, so `use r` has `n = g2 zero big` and not `g2 (suc zero) big`.
module RejLossyFlexPromoteWrongIndex where

-- A unary type of our own: builtin Nat arithmetic would compute `big` at once.
data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

add : Nat → Nat → Nat
add zero    m = m
add (suc n) m = suc (add n m)

mul : Nat → Nat → Nat
mul zero    m = zero
mul (suc n) m = add m (mul n m)

two five : Nat
two  = suc (suc zero)
five = suc (suc (suc two))

pow : Nat → Nat → Nat
pow b zero    = suc zero
pow b (suc n) = mul b (pow b n)

big : Nat
big = pow two (mul five (mul two (suc two)))

postulate
  g2  : Nat → Nat → Nat
  R   : Nat → Set
  use : {n : Nat} → R n → Nat
  Q   : Nat → Set
  mk  : {n : Nat} (r : R n) → Q n

test : R (g2 zero big) → Q (g2 (suc zero) big)
test r0 =
  let f : R (g2 _ big) → Q (g2 _ big)
      f r = mk r
  in f r0
