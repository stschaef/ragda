-- ragda-error: UnequalTerms
-- AccVarOutside, but the check claims Γ ranges over Ty itself rather than
-- Cxt Ty.
module RejVarOutsideWrongType where

module _ (Ty : Set) where
  data Cxt : Set where
    sg : Ty → Cxt

  variable
    Γ : Cxt

postulate
  T : ∀ {a} {A : Set a} → A → Set
  bla : T Γ

check-bla : {Ty : Set} {Γ : Ty} → T Γ
check-bla = bla
