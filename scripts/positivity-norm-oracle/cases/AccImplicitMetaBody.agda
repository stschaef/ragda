-- Succeed/Issue1544's `_∘_`: the clause body `f (g x)` holds the solved
-- meta for `f`'s implicit argument; the analysis runs on instantiateFull'd
-- clauses (preprocessMutuals), so `f` is `++` and the stuck `app n F`
-- below shows `D` strictly positively.
module AccImplicitMetaBody where

open import Agda.Builtin.Nat

_∘_ : ∀ {a b c}
        {A : Set a} {B : A → Set b} {C : {x : A} → B x → Set c} →
        (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) →
        ((x : A) → C (g x))
f ∘ g = λ x → f (g x)

idS : Set → Set
idS X = X

app : Nat → (Set → Set) → Set → Set
app zero    F = F
app (suc n) F = F ∘ idS

data D (n : Nat) : Set where
  c : app n (λ X → D n) Nat → D n
