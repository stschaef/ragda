module RejAliasArgHiddenLambdaValue where
open import Agda.Builtin.Equality

_∘_ : {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
      (g : {a : A} → (b : B a) → C a b) (f : (a : A) → B a) → (a : A) → C a (f a)
g ∘ f = λ x → g (f x)

data N : Set where
  z : N
  s : N → N

h : _
h = s ∘ s

test : h z ≡ s z
test = refl
