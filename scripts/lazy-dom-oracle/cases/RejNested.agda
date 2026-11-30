module RejNested where

open import Common

G : Nat → Set
G n = F (Fun n Bool) (λ g → F Bool (λ b → T b → Fun n Bool))
g : G 1
g h true ()
g h false _ = h
