module AccGenLetRecord where

open import GTLBase

-- The stdlib shape (Data.Tree.AVL.Indexed.Relation.Unary.Any.Properties.Singleton):
-- a record opened in the telescope, its field used by later binders and by
-- the body, with a generalised variable further on.
module M {V : Value} (open Value V renaming (family to Val)) (k : Nat) (v : Val k) (q : Q l) where
  f : Val k
  f = v

  p0 : Val 0
  p0 = pt

f-ok : (W : Value) (v : Value.family W 5) (q : Q 3) → M.f {V = W} 5 v q ≡ v
f-ok W v q = refl

p-ok : (W : Value) (v : Value.family W 5) (q : Q 3) → M.p0 {V = W} 5 v q ≡ Value.pt W
p-ok W v q = refl
