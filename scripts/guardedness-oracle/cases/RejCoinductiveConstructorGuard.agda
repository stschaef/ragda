-- A recursive call under a **coinductive record constructor**, written the way
-- it was written before Agda 2.6.
--
-- This is the one people expect to be accepted and which 2.9.0 rejects, and it
-- is exactly the case that separates "granted guardedness" from "granted
-- guardedness where upstream does".  `function` (`TermCheck.hs:962-968`) has
--
--     Nothing | Order.decreasing guarded -> return Order.le
--
-- with the comment "only a delayed definition can be guarded": a call to a
-- *function* collapses a decreasing guardedness back to `Le`.  So the `lt`
-- that `constructor` put there for the coinductive `_::_` is thrown away
-- again, the corner is `Le`, and the definition is refused.  Only a copattern
-- (`AccCopatternGuarded`) or the musical `♯` survives that line.
--
-- A port that granted guardedness at the constructor and then forgot the
-- `Order.decreasing guarded -> Order.le` arm accepts this file.  Nothing else
-- in this suite would notice.
{-# OPTIONS --guardedness #-}
module RejCoinductiveConstructorGuard where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record Stream (A : Set) : Set where
  coinductive
  constructor _::_
  field
    hd : A
    tl : Stream A
open Stream

repeatCon : Nat → Stream Nat
repeatCon n = n :: repeatCon n
