module OverlapWrongKind where

-- PragmaExpectsUnambiguousConstructorOrFunction (unambiguousConOrDef,
-- ConcreteToAbstract.hs:3283): an OVERLAPS pragma on an ambiguous
-- constructor lists the candidates; on a sort it names the kinds wanted.
-- (Twin: OverlapInstance.)
data D : Set where c : D
data E : Set where c : E

{-# OVERLAPS c #-}

{-# INCOHERENT Set1 #-}
