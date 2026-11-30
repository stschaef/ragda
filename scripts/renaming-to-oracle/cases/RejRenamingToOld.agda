-- Twin of AccRenamingToFirst: once renamed, the old name `to` is gone.
module RejRenamingToOld where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

module A where
  to : Nat
  to = 1

open A renaming ( to to f )

_ : to ≡ 1
_ = refl
