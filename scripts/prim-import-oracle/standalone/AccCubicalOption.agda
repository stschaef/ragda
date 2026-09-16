-- The same import WITH `--cubical`: `agda` 2.9.0 accepts it (exit 0).  This
-- build refuses it, and the refusal is deliberate -- see
-- `prim-import-oracle.sh`'s header and the `KNOWN_OVER_REJECT` list there for
-- the three unported errors that buys.  Listed as a known over-rejection so
-- that the day it is lifted, this row turns green by itself.
{-# OPTIONS --cubical #-}
module AccCubicalOption where

open import Agda.Primitive.Cubical

postulate Q : I -> Set

use : Q i0 -> Q i0
use q = q
