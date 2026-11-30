module IllformedAs where

-- IllformedAsClause (ConcreteToAbstract.hs:2101): `as` followed by a
-- qualified name, and by something that is no name at all.  The clause is
-- discarded: the first import still opens the module.
open import WTBool as W.B

import WTPeano as .as

t : Bool
t = true
