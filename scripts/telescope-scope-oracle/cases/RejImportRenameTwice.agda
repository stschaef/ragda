module RejImportRenameTwice where

-- AccImportRenameTwice with a name neither import exports.
open import Agda.Builtin.Nat

import Agda.Builtin.Nat as N₁ renaming (Nat to A)
import Agda.Builtin.Nat as N₂ renaming (Nat to B)

f : N₁.C → Nat
f x = x
