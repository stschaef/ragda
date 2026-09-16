-- Shared prelude for `scripts/quote-oracle.sh`.  Everything here is
-- self-contained: `Agda.Builtin.Reflection` cannot be loaded by this build
-- (its own imports -- `Agda.Builtin.Sigma`'s `BUILTIN SIGMA` and its explicit
-- `open import Agda.Primitive` -- are refused upstream of any reflection), so
-- the QNAME binding is spelled out on a local postulate.  That is exactly what
-- the pragma means, and real `agda` accepts it too, which is what makes the
-- two columns comparable.

data Bool : Set where
  true false : Bool
{-# BUILTIN BOOL  Bool  #-}
{-# BUILTIN TRUE  true  #-}
{-# BUILTIN FALSE false #-}

data Unit : Set where
  unit : Unit

data Empty : Set where

-- The discriminator.  A plain type error would say only "this was rejected";
-- `T` says *which* name the implementation picked, because `T` of the wrong
-- answer is uninhabited.
T : Bool -> Set
T true  = Unit
T false = Empty

postulate Name : Set
{-# BUILTIN QNAME Name #-}

-- Two postulates of the same type, so that quoting the wrong one is invisible
-- to the type checker and visible only through `isA`.
postulate a b : Set

record R : Set1 where
  field
    fst : Set
    snd : Set

data D : Set where
  mk : D

-- The only way this suite can read a `Name` back: a literal pattern match,
-- which is the pattern-position half of `quote` under test.  `isA (quote a)`
-- must reduce to `true` and `isA (quote b)` to `false`; an implementation that
-- quotes "some name" rather than "this name" fails one of the two.
isA : Name -> Bool
isA (quote a) = true
isA _         = false

isFst : Name -> Bool
isFst (quote R.fst) = true
isFst _             = false

isMk : Name -> Bool
isMk (quote mk) = true
isMk _          = false

-- Two datatypes with a constructor of the same name, both in scope
-- unqualified, so that `quote amb` is `A.Con` with two alternatives and
-- `quotedName`'s `unambiguous` has something to refuse.
data E1 : Set where
  amb : E1

data E2 : Set where
  amb : E2
