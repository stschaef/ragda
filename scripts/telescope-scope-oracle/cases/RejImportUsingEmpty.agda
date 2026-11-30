module RejImportUsingEmpty where

import Agda.Builtin.Nat using ()

-- Nothing of the module is exported to the qualified name (agda: NotInScope).
x = Agda.Builtin.Nat.zero
