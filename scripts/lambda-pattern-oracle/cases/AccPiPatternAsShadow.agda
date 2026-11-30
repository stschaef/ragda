module AccPiPatternAsShadow where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- The binder's name is bound before its pattern's variables
-- (ConcreteToAbstract.hs, toAbstract (C.Binder p o n)): in the codomain `p`
-- is the pattern variable, the second component.
sh : (p@(m , p) : Σ Nat (λ _ → Nat)) → Σ Nat (p ≡_)
sh = λ (_ , p) → (p , refl)
