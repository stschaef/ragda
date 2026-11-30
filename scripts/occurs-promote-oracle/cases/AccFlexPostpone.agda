-- AccLossyFlexPromote without the option and with a small `big`: the
-- flexible occurrence postpones, the YesUnfold retry promotes the meta under
-- the postulate `g2` (weakly rigid once unfolding is on) and terminates.
module AccFlexPostpone where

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
big = pow two two

postulate
  g2  : Nat → Nat → Nat
  R   : Nat → Set
  use : {n : Nat} → R n → Nat

test : R (g2 zero big) → Nat
test r0 =
  let f : R (g2 _ big) → Nat
      f r = use r
  in f r0
