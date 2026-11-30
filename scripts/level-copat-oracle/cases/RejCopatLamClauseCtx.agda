module RejCopatLamClauseCtx where
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

record R {A B : Set} (f : A → B) : Set where
  field
    g : B → A
    rinv : ∀ b → f (g b) ≡ b

record E (A B : Set) : Set where
  field
    fun : A → B
    inv : B → A
    sec : ∀ b → fun (inv b) ≡ b

h : {A B : Set} → E A B → Σ (A → B) R
h e = E.fun e , λ where
  .R.g → λ b → E.inv e (E.fun e (E.inv e b))
  -- `.R.g` is `inv ∘ fun ∘ inv`, so `sec e` does not prove `.R.rinv`.
  .R.rinv → E.sec e
