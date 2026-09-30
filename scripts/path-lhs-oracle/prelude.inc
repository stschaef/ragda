-- Shared prelude for the path-copattern left-hand-side oracle
-- (`telViewUpToPathBoundary'`, `IApplyP`, `checkIApplyConfluence`).  Spliced
-- into every fixture, so that an `Acc*`/`Rej*` twin differs only in its body.

open import Agda.Primitive
open import Agda.Primitive.Cubical
  renaming ( primIMin to _∧_
           ; primIMax to _∨_
           ; primINeg to ~_
           )
open import Agda.Builtin.Cubical.Path
