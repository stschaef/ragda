-- agda-categories' Categories.Diagram.End, reduced.
--
-- Inside record End, `module wedge = Wedge wedge` is checked with the field
-- `wedge` bound as `Var 0`, so its copy of the projection-like
-- `Wedge.dinatural.α` takes the `isVar0` arm of copyDef
-- (Monad/Signature.hs:745) and stays projection-like.  `open wedge public`
-- and `open Wedge` then overload `dinatural.α`; both candidates have the same
-- `projOrig`, so upstream (Rules/Application.hs:1500) has one group and picks
-- its first member.  The principal argument's domain `Wedge` is the copy
-- `_.Wedge` from `open W C`, which `makeProjection` must unfold
-- (`reduceDefCopies`, ProjectionLike.hs:434).
module AccPLVar0Overload where

open import Agda.Builtin.Equality

record Cat : Set₁ where
  field Obj : Set

module W (C : Cat) where
  open Cat C

  record D : Set where
    field α β : Obj → Obj

  record Wedge : Set where
    field E : Obj
          dinatural : D
    module dinatural = D dinatural

module E (C : Cat) where
  open W C
  open Cat C

  record End : Set where
    field
      wedge : Wedge

    module wedge = Wedge wedge
    open wedge public
    open Wedge

    field
      universal : ∀ {V : Wedge} {A} → wedge.dinatural.α A ≡ dinatural.α V A

    ok₁ : (a : Obj) → dinatural.α wedge a ≡ D.α (Wedge.dinatural wedge) a
    ok₁ a = refl

    ok₂ : (V : Wedge) (a : Obj) → dinatural.α V a ≡ D.α (Wedge.dinatural V) a
    ok₂ V a = refl

    ok₃ : (a : Obj) → wedge.dinatural.α a ≡ D.α (Wedge.dinatural wedge) a
    ok₃ a = refl

  ok₄ : (e : End) (a : Obj) → End.wedge.dinatural.α e a ≡ D.α (Wedge.dinatural (End.wedge e)) a
  ok₄ e a = refl
