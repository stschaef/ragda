module InstOptDepField where

postulate
  Kf : Set
  useKf : {{_ : Kf}} -> Set

record RK : Set where
  field
    instance
      kf : Kf

open RK {{...}} public

postulate
  instance rk : RK
