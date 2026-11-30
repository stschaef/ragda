module AccAliasArgHiddenLambda where
open import Agda.Builtin.Equality

-- Cubical.Foundations.Function's dependent composition.
_∘_ : {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
      (g : {a : A} → (b : B a) → C a b) (f : (a : A) → B a) → (a : A) → C a (f a)
g ∘ f = λ x → g (f x)

data N : Set where
  z : N
  s : N → N

-- An alias (`h : _`, no patterns) is checked with `checkDontExpandLast`,
-- which affects the top-level application only: the argument `s` is checked
-- by `checkExpr'`, whose `doExpandLast` lets `tryInsertHiddenLambda` turn it
-- into `λ {a} → s` against `{a : N} → (b : B a) → C a b`.
h : _
h = s ∘ s

test : h z ≡ s (s z)
test = refl

-- The same inside a where block (Cubical.Foundations.Equiv's
-- `precomposesToId→Equiv`).
f : N → N
f n = k n
  where
    k : _
    k = s ∘ (s ∘ s)

test' : f z ≡ s (s (s z))
test' = refl
