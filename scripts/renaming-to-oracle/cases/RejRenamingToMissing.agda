-- `renaming ( to to )`: the second `to` is the keyword, and no target follows.
module RejRenamingToMissing where
open import Agda.Builtin.Nat

module A where
  to : Nat
  to = 1

open A renaming ( to to )
