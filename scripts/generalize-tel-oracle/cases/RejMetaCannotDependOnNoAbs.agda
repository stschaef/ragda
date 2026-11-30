module RejMetaCannotDependOnNoAbs where
open import Agda.Builtin.Equality

-- `_` is created where only A is in scope; the equation would solve it to
-- `A → B`, which mentions B.  agda: cannot depend on B.
test : (A : Set) → (x : _) → (B : Set) → (f : A → B) → f ≡ x → Set
test A x B f p = A
