module RejCopyProjLet where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Mon : Set₁ where
  field
    C : Set
    op : C → C → C
    e : C
g : (M : Mon) → ∀ a b → Mon.op M a a ≡ Mon.op M b b
g M a b = let open Mon M in refl
