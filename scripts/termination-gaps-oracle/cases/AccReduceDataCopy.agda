-- The data-copy half of `tryReduceNonRecursiveClause`: a type copied by a
-- module application reduces through its `dataClause` (`copyDef`'s
-- one-clause definition, `Monad/Signature.hs:787`).  Here the copy's
-- argument is closed and the block terminates; `RejReduceDataCopy` is the
-- `~/agda/test/Fail/Issue7751` shape, where the argument is the definition
-- itself.
module AccReduceDataCopy where

open import Agda.Builtin.Nat

module M (X : Set) where
  data X' : Set where
    mk : X → X'

T : Set
open M Nat
T = X'

t : T
t = mk 3
