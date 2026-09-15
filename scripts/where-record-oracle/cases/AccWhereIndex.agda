-- The de Bruijn row.  `h`'s ascribed type mentions `b`, the FIRST of the
-- clause's two pattern variables.  A where-module telescope short or long by
-- one turns `T b` inside the block into `T c` (or a dangling index), and the
-- argument `p : T b` then does not fit.
--
-- Its neighbour is `RejWhereIndex`, which differs in exactly one letter.
module AccWhereIndex where

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

g : (b c : Bool) → T b → Unit
g b c p = h p
  where
    h : T b → Unit
    h q = unit
