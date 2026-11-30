-- The `isVar0` copy `wedge.dinatural.α` (projection-like, AccPLVar0Overload)
-- used directly, outside the record, equated by refl to the other field.
-- Must be rejected.
module RejPLVar0Copy where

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

  bad : (e : End) (a : Obj) → End.wedge.dinatural.α e a ≡ D.β (Wedge.dinatural (End.wedge e)) a
  bad e a = refl
