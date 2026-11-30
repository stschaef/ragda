-- 1lab Cat.Univalent's `renaming ( to to iso→path ; … )`.
module AccRenamingToFirst where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

module A where
  to : Nat
  to = 1
  from : Nat
  from = 2

open A renaming ( to to f ; from to to )

_ : f ≡ 1
_ = refl

_ : to ≡ 2
_ = refl
