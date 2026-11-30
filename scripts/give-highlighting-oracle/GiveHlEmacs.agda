-- What agda2-mode sends: a NonInteractive Indirect load, then a give of
-- the hole's text with the hole's range.
module GiveHlEmacs where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

plus : Nat → Nat → Nat
plus m n = {!suc m!}
