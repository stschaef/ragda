module RejUselessPublicLetNotExported where

import Agda.Builtin.Bool as B

x : B.Bool
x = let open B public in true

-- The let's open does not reach past the let.
y : B.Bool
y = true
