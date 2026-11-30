module RejEarlierClauseIR where

-- The sibling of AccEarlierClauseIR: `El c2` reduces to `Bool`, so `P y`
-- with `y : El c2` is ill typed.  Publishing the wrong clause (or a
-- clause's body at the wrong constructor) would accept this.

data Nat : Set where
  zero : Nat
  suc : Nat → Nat

data Bool : Set where
  true false : Bool

postulate P : Nat → Set

data U : Set
El : U → Set

data U where
  c1 : U
  c2 : U
  c3 : El c2 → U

El c1 = Nat
El c2 = Bool
El (c3 y) = P y
