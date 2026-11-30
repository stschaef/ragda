module RejPLWith where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record P (A : Set) : Set where
  constructor mk
  field the : A
open P

g : (A : Set) → P A → A
g A p with the p
... | a = a

bad : g Bool (mk true) ≡ false
bad = refl
