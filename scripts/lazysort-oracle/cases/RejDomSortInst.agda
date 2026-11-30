-- A domain's sort after substitution: `A : Set l` at `l := lzero`
-- does not admit `Set`.
module RejDomSortInst where

open import Agda.Primitive

f : (l : Level) → (A : Set l) → Set l
f l A = A

g : Set₁
g = f lzero Set
