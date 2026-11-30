module MustPL8686Irr where
-- ~/agda/test/Fail/Issue8686.agda: a projection-like function over a data
-- type with an IRRELEVANT parameter must not drop it (the principal
-- argument's type does not determine it).  agda 2.9.0 predates the fix.
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record ⊤ : Set where

data D .(A : Set) : Set where
  c₁ c₂ : D A

select : {A : Set} → D A → A → A → A
select c₁ a = λ _ → a
select c₂ _ = λ b → b

lemma : (x : D ⊤) (a b : Bool) → select {Bool} x a ≡ select {Bool} x b
lemma x a b = refl

app : {g h : Bool → Bool} → g ≡ h → g true ≡ h true
app refl = refl

boom : true ≡ false
boom = app (lemma c₁ true false)
