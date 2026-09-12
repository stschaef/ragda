-- Mutual structural recursion under `--without-K`.
--
-- The masks are computed once per definition, before extraction, and stored
-- per `(name, [projection])` pair; the call graph then spans the whole SCC.
-- This is the case that notices a mask attached to the wrong member of an
-- SCC: `ping` and `pong` recurse on *different* argument positions, so a
-- mask list looked up under the wrong name would mask the descending one.
{-# OPTIONS --without-K #-}
module AccMutualNoK where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Bool : Set where
  true false : Bool

mutual
  even : Nat → Bool
  even zero    = true
  even (suc n) = odd n

  odd : Nat → Bool
  odd zero    = false
  odd (suc n) = even n

mutual
  ping : Nat → Nat → Nat
  ping zero    m = m
  ping (suc n) m = pong n m

  pong : Nat → Nat → Nat
  pong n zero    = n
  pong n (suc m) = ping n m
