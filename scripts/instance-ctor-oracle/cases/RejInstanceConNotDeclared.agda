module RejInstanceConNotDeclared where

record U : Set where
  constructor u

postulate
  f : {{_ : U}} → Set

g : Set
g = f
