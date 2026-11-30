module RejUselessPublicNoOpenNotReexported where

open import WAUselessPublic

-- `module C = B public` without `open` opens nothing: true is not in scope.
x : C.Bool
x = true
