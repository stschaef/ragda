-- addDisplayForms (Monad/Signature.hs:370) for module applications made
-- under module parameters: a copy's display form is Open at the module's
-- checkpoint, matches the parameters literally, and is used only where the
-- copy's name is in scope.  Inside M the goals print with the opened names
-- (Type, op x); outside M they print with the originals.
module DisplayFormParams where

record R : Set₁ where
  field
    Type : Set
    el   : Type

postulate
  A  : Set
  Pr : A → Set

module P (X : Set) where
  postulate
    op : X → X

module M (x : A) (r₁ : R) (y : A) where
  open R r₁
  open P A

  r₂ : R
  r₂ = record { Type = A ; el = x }

  g0 : R.Type r₂
  g0 = {!!}

  g1 : R.Type r₁
  g1 = {!!}

  g2 : Pr (P.op A x)
  g2 = {!!}

  g3 : (r : R) → R.Type r₁ → R.Type r → Pr (P.op A y)
  g3 = {!!}

-- The record value is the last parameter: the copy stays a projection.
module N (z : A) (f : R) where
  open R f

  g4 : R.Type f
  g4 = {!!}

  g5 : (r : R) → R.Type r → R.Type f
  g5 = {!!}

g6 : (a : A) (r : R) → R.Type r → Pr (P.op A a)
g6 = {!!}
