-- Succeed/Issue3164's shape: used *outside* the module, the parameter Ty
-- stays a leading generalisable argument (abstract adds size tel to nGen),
-- so bla generalises over {Ty} and {Γ : Cxt Ty}.
module AccVarOutside where

module _ (Ty : Set) where
  data Cxt : Set where
    sg : Ty → Cxt

  variable
    Γ : Cxt

postulate
  T : ∀ {a} {A : Set a} → A → Set
  bla : T Γ

check-bla : {Ty : Set} {Γ : Cxt Ty} → T Γ
check-bla = bla
