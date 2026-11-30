module MustPL8686ModuleApp where
-- ~/agda/test/Fail/Issue8686ModuleApp.agda: a data type copied by a module
-- application reduces to an instance of the original (N.D B to M.D ⊤ for
-- every B), so a function over N.D B must not become projection-like.
-- agda 2.9.0 predates the fix.
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record ⊤ : Set where

module M (A : Set) where
  data D : Set where
    c₁ c₂ : D

module N (B : Set) = M ⊤

select : {B : Set} → N.D B → B → B → B
select N.c₁ a = λ _ → a
select N.c₂ _ = λ b → b

lemma : (x : N.D Bool) (a b : Bool) → select x a ≡ select x b
lemma x a b = refl

app : {g h : Bool → Bool} → g ≡ h → g true ≡ h true
app refl = refl

boom : true ≡ false
boom = app (lemma (N.c₁ {Bool}) true false)
