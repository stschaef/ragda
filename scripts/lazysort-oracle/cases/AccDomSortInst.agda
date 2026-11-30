-- A domain's sort after substitution: `A : Set l` at `l := lsuc lzero`
-- admits `Set`.
module AccDomSortInst where

open import Agda.Primitive

f : (l : Level) → (A : Set l) → Set l
f l A = A

g : Set₁
g = f (lsuc lzero) Set
