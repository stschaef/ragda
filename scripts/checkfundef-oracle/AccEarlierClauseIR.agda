module AccEarlierClauseIR where

-- Succeed/Issue7181's induction-recursion: the third clause of El is only
-- well typed because `El c2` reduces by the SECOND clause while the third is
-- checked (`inTopContext $ addClauses name [c]`, Rules/Def.hs:292).  This
-- port published the clauses so far only for copattern definitions.

data Nat : Set where
  zero : Nat
  suc : Nat → Nat

postulate P : Nat → Set

data U : Set
El : U → Set

data U where
  c1 : U
  c2 : U
  c3 : El c2 → U

El c1 = Nat
El c2 = Nat
El (c3 y) = P y
