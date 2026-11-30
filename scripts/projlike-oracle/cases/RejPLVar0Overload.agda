-- AccPLVar0Overload's shape, with the overloaded `dinatural.α` (whose
-- candidates are the `isVar0` copy `wedge.dinatural.α` and `Wedge.dinatural.α`)
-- equated by refl to the *other* field.  Must be rejected.
module RejPLVar0Overload where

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

    bad : (a : Obj) → dinatural.α wedge a ≡ D.β (Wedge.dinatural wedge) a
    bad a = refl
