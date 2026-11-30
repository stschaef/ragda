module RejImportUsingTwice where

import Agda.Builtin.Nat using (Nat)
import Agda.Builtin.Nat using (zero)

-- Cumulative imports widen to Nat and zero, not to suc (agda: NotInScope).
x : Agda.Builtin.Nat.Nat
x = Agda.Builtin.Nat.suc Agda.Builtin.Nat.zero
