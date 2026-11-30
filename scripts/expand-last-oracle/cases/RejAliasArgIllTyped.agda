module RejAliasArgIllTyped where

_∘_ : {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
      (g : {a : A} → (b : B a) → C a b) (f : (a : A) → B a) → (a : A) → C a (f a)
g ∘ f = λ x → g (f x)

data N : Set where
  z : N
  s : N → N

data M : Set where
  m : M

-- The inserted hidden lambda does not make `m` a function.
h : _
h = s ∘ (λ (x : M) → m)
