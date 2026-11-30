module AccNamedPatternsInOrder where

f : Set -> {A : Set} -> {B : Set} -> {C : Set} -> Set
f _ {A = A} {C = C} = A

g : Set -> {A : Set} -> {B : Set} -> {C : Set} -> Set
g _ {B = B} = B
