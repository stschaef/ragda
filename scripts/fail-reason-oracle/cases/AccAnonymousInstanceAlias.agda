module AccAnonymousInstanceAlias where

record R (T : Set) : Set where
  field
    f : T → T

postulate use : {T : Set} → T → Set

module _ {A B : Set} (ra : R A) (rb : R B) (pri : {T : Set} → {{r : R T}} → T) where

  instance
    _ = ra

  x : A
  x = pri

  w : Set
  w = use pri
