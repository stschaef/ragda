module AccImportRenameValue where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

import Agda.Builtin.Nat as N₁ renaming (zero to k)
import Agda.Builtin.Nat as N₂ renaming (suc to j)

t : N₂.j N₁.k ≡ 1
t = refl
