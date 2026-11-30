-- Levels reached through substitution print as agda prints them
-- (test/interaction/Issue3000).  `Type lzero` unfolds to a sort whose level
-- is the atom `lzero`: upstream's normalise'/simplify' reduce that atom (the
-- level builtins are primitives, Primitive.hs:664) and levelMax flattens it,
-- so the goal prints `Set`, not `Set lzero`.  A sort meta solved by `Set _l`
-- with `_l := 0` prints `Set` because instantiateFull rebuilds levels with
-- levelMax (Reduce.hs:1647).  A display form whose argument is `lzero`
-- still matches in a normalised goal (test/interaction/Issue564).
open import Agda.Primitive

Type : (i : Level) → Set (lsuc i)
Type i = Set i

postulate
  T : (i : Level) (A : Type i) → Set

x : Type lzero
x = {!!}

y : Type (lsuc lzero)
y = {!!}

z : Set
z = T lzero {!!}

w : Type lzero
w = {!!}

v : (a : Level) → Type (a ⊔ lzero)
v a = {!!}

postulate
  B : Level → Set

module M (ℓ : Level) where
  postulate b : B ℓ

postulate
  Q : B lzero → Set

open M lzero

q : Q b
q = {!!}
