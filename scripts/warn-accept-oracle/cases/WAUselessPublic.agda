module WAUselessPublic where

-- `public` without `open` is ignored (UselessPublicNoOpen).
import Agda.Builtin.Bool as B public

module C = B public

-- `public` with `open` reexports.
open import Agda.Builtin.Nat public
