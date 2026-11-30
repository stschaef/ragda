module AbsImp.InsideRefl where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

abstract
  Answer : Set
  Answer = Bool

  yes : Answer
  yes = true

  -- Inside the block the definition unfolds (in bodies; a type signature is
  -- checked in ConcreteMode, so `yes ≡ true` could not even be stated here).
  unfold : Answer ≡ Bool
  unfold = refl

  as-bool : Bool
  as-bool = yes
