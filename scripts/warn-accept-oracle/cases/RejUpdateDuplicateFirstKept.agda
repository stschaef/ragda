module RejUpdateDuplicateFirstKept where

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

record D : Set where
  field x : Bool

u : D → D
u d = record d { x = true ; x = false }

second : (d : D) → D.x (u d) ≡ false
second d = refl
