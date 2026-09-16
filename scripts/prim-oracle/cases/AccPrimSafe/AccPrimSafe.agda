{-# OPTIONS --safe #-}
module AccPrimSafe where

-- `--safe` is coinfective and `Agda.Primitive` is itself `--safe`, so the
-- implicit import satisfies it.  If the implicit load ever stopped being
-- checked under the imported module's own OPTIONS this would break.
open Agda.Primitive
