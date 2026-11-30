module RejPLInside where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

module M (X : Set) where
  record P (A : Set) : Set where
    constructor mk
    field the : A

  get : (A : Set) → P A → A
  get A p = P.the p

  -- Inside the parameterised module the module parameter is applied first
  -- (freeVarsToApply), then the user's arguments.
  bad-inside : get Bool (mk true) ≡ false
  bad-inside = refl
