-- checkSectionApplication' instantiateFull's the module arguments
-- (Rules/Decl.hs:1100), and instantiateFull' ends in etaOnce: `M fe` with
-- `fe` of a hidden-Pi type is elaborated `λ {A} → fe {_}` and stored as
-- `fe`.  getDefinition of the copy shows which one was stored.
module AccSectionArgEta where

open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

postulate
  fe : {A : Set} → A → A

module M (f : {A : Set} → A → A) where
  g : Bool → Bool
  g b = f b

module N = M fe

-- Is the copy's body `M.g x` with `x` a bare name?
macro
  argIsName : Name → Term → TC ⊤
  argIsName n hole = bindTC (getDefinition n) λ where
    (function (clause _ _ (def _ (arg _ (def _ []) ∷ _)) ∷ [])) →
      unify hole (con (quote true) [])
    _ → unify hole (con (quote false) [])

test : argIsName N.g ≡ true
test = refl
