-- The cubical prelude, inline.
--
-- `Agda.Primitive.Cubical` is not importable by this port yet (see
-- `scripts/cubical-oracle.sh`), and a two-file test would measure the import
-- machinery rather than the interval.  This is that module's own text, minus
-- the `COMPILE JS` pragmas and `--safe`, so that both binaries see exactly the
-- declarations the real prelude makes.

{-# BUILTIN CUBEINTERVALUNIV IUniv #-}
{-# BUILTIN INTERVAL I  #-}

{-# BUILTIN IZERO    i0 #-}
{-# BUILTIN IONE     i1 #-}

infix  30 primINeg
infixr 20 primIMin primIMax

primitive
    primIMin : I → I → I
    primIMax : I → I → I
    primINeg : I → I

{-# BUILTIN ISONE    IsOne    #-}

postulate
  itIsOne : IsOne i1
  IsOne1  : ∀ i j → IsOne i → IsOne (primIMax i j)
  IsOne2  : ∀ i j → IsOne j → IsOne (primIMax i j)

{-# BUILTIN ITISONE  itIsOne  #-}
{-# BUILTIN ISONE1   IsOne1   #-}
{-# BUILTIN ISONE2   IsOne2   #-}

{-# BUILTIN PARTIAL  Partial  #-}
{-# BUILTIN PARTIALP PartialP #-}

primitive
  primTransp : ∀ {ℓ} (A : (i : I) → Set (ℓ i)) (φ : I) (a : A i0) → A i1
  primHComp  : ∀ {ℓ} {A : Set ℓ} {φ : I} (u : ∀ i → Partial φ A) (a : A) → A

-- `Q` is the observation.  `I` lives in `IUniv`, so no equality type applies
-- to an interval expression directly; a family indexed by `I` turns "did
-- `primIMin i0 x` reduce to `i0`?" into a conversion the checker must decide,
-- and the `Acc`/`Rej` pair then pins *which* endpoint it reduced to.  That is
-- the `T true = Unit ; T false = Empty` technique, at the interval.
postulate Q : I → Set
postulate x y : I
