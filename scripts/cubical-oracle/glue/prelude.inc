-- The `Glue` prelude, **declared here rather than imported**.
--
-- `Agda/Builtin/Cubical/Glue.agda` would be the natural source for
-- `primGlue`/`prim^glue`/`prim^unglue`, and it is not usable: it re-exports
-- `Agda/Builtin/Cubical/Equiv.agda`, which opens `HCompU.Helpers`, whose
-- `hfill` is an extended lambda — and extended lambdas are unported
-- (`Rules/Def.hs`).  A suite that imported it would measure that and nothing
-- else, under both binaries it would measure *different* things, and every row
-- would be about a gap in someone else's module.
--
-- So the three primitives are declared here, against a `_≃_` and an `equivFun`
-- that are postulates.  **`agda` accepts this file too** — that is the point,
-- and it is checked: `{-# BUILTIN EQUIV #-}` and `{-# BUILTIN EQUIVFUN #-}`
-- are `BuiltinUnknown (Just t) (const $ const $ return ())` upstream, i.e. the
-- *type* is the whole of the obligation and there is no verification hook.  So
-- both binaries see exactly the same declarations and the comparison is real.
--
-- # What this shape can and cannot see
--
-- It **cannot** see "a `Glue` whose equivalence is not an equivalence".  With
-- the real `_≃_`, `T o ≃ A` unfolds to `Σ (T o → A) isEquiv` and handing
-- `primGlue` a non-equivalence is a plain type error; with `_≃_` postulated
-- there is nothing to check.  But `agda` behaves identically on this file, so
-- such a case would be `AGDA-MISMATCH`, not evidence — a `Rej` whose twin
-- `agda` also rejects for the reason the case is named after is the only kind
-- worth writing.  That case belongs to whoever lands extended lambdas.
--
-- It **can** see every equation of the three primitives, because every one of
-- them is a question about *which value* came out, and `obs`/`useA`/`useB`
-- below turn each into a conversion the checker has to decide.

open import Agda.Primitive
open import Agda.Primitive.Cubical

postulate
  _≃_      : ∀ {a b} (A : Set a) (B : Set b) → Set (a ⊔ b)
  equivFun : ∀ {a b} {A : Set a} {B : Set b} → A ≃ B → A → B
{-# BUILTIN EQUIV    _≃_      #-}
{-# BUILTIN EQUIVFUN equivFun #-}

primitive
  primGlue    : ∀ {ℓ ℓ'} (A : Set ℓ) {φ : I}
    → (T : Partial φ (Set ℓ')) → (e : PartialP φ (λ o → T o ≃ A))
    → Set ℓ'
  prim^glue   : ∀ {ℓ ℓ'} {A : Set ℓ} {φ : I}
    → {T : Partial φ (Set ℓ')} → {e : PartialP φ (λ o → T o ≃ A)}
    → (t : PartialP φ T) → (a : A) → primGlue A T e
  prim^unglue : ∀ {ℓ ℓ'} {A : Set ℓ} {φ : I}
    → {T : Partial φ (Set ℓ')} → {e : PartialP φ (λ o → T o ≃ A)}
    → primGlue A T e → A
  -- Declared in `Agda/Builtin/Cubical/HCompU.agda` beside `prim^glueU`, with
  -- the comment "Needed for transp"; re-declared here because that module is
  -- unreachable for the reason at the top of this file.
  primFaceForall : (I → I) → I

-- The two sides to tell apart, and a second inhabitant of each, so that a
-- case can ask *which* element came out and not merely which type.
postulate
  A B : Set
  a a₂ : A
  b b₂ : B
  ee ee₂ : B ≃ A
  ψ : I

-- `obs X z` forces `z : X`, so `obs G b` accepts exactly when `G` converts to
-- `B`.  This is the `T true = Unit ; T false = Empty` technique: the `Acc`/`Rej`
-- pair pins which of two *distinct* things the operation produced, and a wrong
-- face is a well-typed term that only a pair like this sees.
postulate obs : (X : Set) → X → Set

-- The same instrument one level down, for the cases whose answer is an
-- *element* rather than a type.  `PA`/`useA` observe a value of `A`,
-- `PB`/`useB` a value of `B`.
postulate
  PA   : A → Set
  useA : (z : A) → PA z → Set
  PB   : B → Set
  useB : (z : B) → PB z → Set

-- `Q`/`use`, as in the interval prelude next door: `I` lives in `IUniv`, so no
-- equality type applies to an interval expression and a family indexed by `I`
-- is what turns "what did `primFaceForall` compute to?" into a conversion.
postulate
  Q   : I → Set
  use : (j : I) → Q j → Set
