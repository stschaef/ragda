-- A codomain's sort after absApp: the result type of `F l` lives in
-- `Set (lsuc l)`, so `F (lsuc lzero)` is a `Set₂`, used where one is
-- expected.
module AccCodSortApp where

open import Agda.Primitive
open import Agda.Builtin.Equality

postulate X : Set

F : (l : Level) → Set l → Set (lsuc l)
F l A = Set l

T : Set₂
T = F (lsuc lzero) (X → Set)

e : F lzero X ≡ Set
e = refl
