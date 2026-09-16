-- The accepting half of the pattern-`let` pair: a record pattern, which IS
-- irrefutable, so the single clause it becomes is complete.
module AccLetPatRecord where

open import Agda.Builtin.Equality

data Tag : Set where
  a b : Tag

record Pair : Set where
  constructor _,_
  field fst snd : Tag

test : Tag
test = let (x , y) = (a , b) in y

_ : test ≡ b
_ = refl
