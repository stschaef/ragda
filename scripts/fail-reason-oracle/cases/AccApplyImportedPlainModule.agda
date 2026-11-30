module AccApplyImportedPlainModule where
-- A parameterless nested module of a (transitive) import has a section, so
-- an argument-free application of it is not a hole.  The copies compute,
-- pinned by refl.  Helpers: FrNest.agda, FrNestMid.agda.

open import FrNest using (Bool; true; false)
import FrNestMid as Mid

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

_ : Mid.P.val == true
_ = refl

_ : Mid.I.val false == false
_ = refl

module Q = Mid.P

_ : Q.val == true
_ = refl
