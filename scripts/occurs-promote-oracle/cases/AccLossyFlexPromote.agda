{-# OPTIONS --lossy-unification #-}
-- metaCheck under --lossy-unification (Occurs.hs:282, issue #6759): the
-- `_` in f's type is a meta at quantity 0 (it is made while checking a
-- type), still open when `use r` assigns `?n := g2 _ big`.  It sits under
-- `g2`, a flexible position in the NoUnfold pass.  With the option it is
-- promoted there and then; without it the occurs check postpones and is
-- retried with YesUnfold, which reduces every node of the solution and so
-- normalises `big`.
module AccLossyFlexPromote where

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

test : R (g2 zero big) → Nat
test r0 =
  let f : R (g2 _ big) → Nat
      f r = use r
  in f r0
