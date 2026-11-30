module AccCopatSelfEta where
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

record R (A : Set) : Set where
  field lower : A
open R

postulate A : Set

F : A → R A
F a .lower = a

test : (b : R A) → F (b .lower) ≡ b
test b = refl

G : Σ (A → R A) (λ f → (b : R A) → f (b .lower) ≡ b)
G .fst a .lower = a
G .snd b = refl
