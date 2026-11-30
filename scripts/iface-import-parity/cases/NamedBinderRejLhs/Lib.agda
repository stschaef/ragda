module Lib where
open import Agda.Builtin.Nat

-- Named domains whose name is NOT the bound variable: `{x = y : Nat}` is a
-- domain named `x` (what `f {x = …}` matches) binding `y`.  The binder name
-- is the fallback when a Dom has no name, so a name lost on the way through
-- the interface shows only here.
f : {x = y : Nat} → Nat
f {x = y} = y

g : {a = b : Nat} {c = d : Nat} → Nat
g {a = b} {c = d} = b - d

T : Set
T = {x = y : Nat} → Nat
