module CoRecord where

record Stream (A : Set) : Set where
  coinductive
  field
    hd : A
    tl : Stream A
open Stream

repeat : {A : Set} → A → Stream A
hd (repeat a) = a
tl (repeat a) = repeat a
