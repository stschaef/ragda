module RejImportRenameValue where

-- Two renamings of different constructors to one alias name: the merged
-- export must keep them distinct (`N.k` is zero or suc, never confused).
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

import Agda.Builtin.Nat as N₁ renaming (zero to k)
import Agda.Builtin.Nat as N₂ renaming (suc to k)

t : N₁.k ≡ 1
t = refl
