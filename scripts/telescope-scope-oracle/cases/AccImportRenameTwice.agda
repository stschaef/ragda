module AccImportRenameTwice where

-- test/Succeed/Issue5048's scope half: two `import … as … renaming` of the
-- same module accumulate, so both aliases' renamed names resolve.
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

import Agda.Builtin.Nat as N₁ renaming (Nat to A)
import Agda.Builtin.Nat as N₂ renaming (Nat to B)

f : N₁.A → Nat
f x = x

g : N₂.B → Nat
g x = x

t : f 1 ≡ g 1
t = refl
