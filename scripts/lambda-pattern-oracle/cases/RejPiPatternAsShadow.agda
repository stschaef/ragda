module RejPiPatternAsShadow where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- `p` in the codomain is the second component (a Nat), not the pair, so
-- `p ≡_` at the pair type is ill-typed.  Binding the as-name *after* the
-- pattern made `p` the pair and accepted this.
sh : (p@(m , p) : Σ Nat (λ _ → Nat)) → Σ (Σ Nat (λ _ → Nat)) (p ≡_)
sh = λ q → (q , refl)
