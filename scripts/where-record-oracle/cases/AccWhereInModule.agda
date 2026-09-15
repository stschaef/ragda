-- A `where` block inside a PARAMETERISED module.  The block's section
-- telescope is `getContextTelescope`, which here is the module's parameter
-- followed by the clause's pattern variable -- two binders from two different
-- sources, in that order.
--
-- `h`'s type mentions BOTH: `X` is the module parameter and `b` the pattern
-- variable.  A telescope that recorded only one of them, or recorded them the
-- other way round, cannot type this.
module AccWhereInModule where

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

module M (X : Set) where

  f : (b : Bool) → T b → X → X
  f b p x = h p x
    where
      h : T b → X → X
      h q y = y

g : Unit → Unit
g u = M.f Unit true unit u
