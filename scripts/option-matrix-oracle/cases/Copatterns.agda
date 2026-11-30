module Copatterns where

record P (A B : Set) : Set where
  field
    fst : A
    snd : B
open P

swap : {A B : Set} → P A B → P B A
fst (swap p) = snd p
snd (swap p) = fst p
