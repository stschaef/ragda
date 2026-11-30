module RejCopatSelfEta where
-- AccCopatSelfEta with the first copattern clause answering a constant: the
-- second clause's `G .fst (b .lower) ≡ b` is then false.  Eta-expanding at
-- `R A` must still reduce the published clause, and then disagree.
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

record R (A : Set) : Set where
  field lower : A
open R

postulate
  A : Set
  a₀ : A

G : Σ (A → R A) (λ f → (b : R A) → f (b .lower) ≡ b)
G .fst a .lower = a₀
G .snd b = refl
