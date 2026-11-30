module AccUselessPublicLet where

import Agda.Builtin.Bool as B

-- `public` in a let is ignored (UselessPublicLet); the open still works.
x : B.Bool
x = let open B public in true
