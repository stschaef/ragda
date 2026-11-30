module AccHereditarySingleton where

record Unit : Set where

record Pair : Set where
  field
    fst : Unit
    snd : Unit → Unit

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

p : Pair
p = _

q : (Unit → Pair) → Pair
q f = f _

same : (x y : Pair) → x ≡ y
same x y = refl
