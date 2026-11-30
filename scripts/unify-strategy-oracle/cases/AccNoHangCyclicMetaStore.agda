-- Succeed/Issue234's signature, without the split.  Elaborating
-- `f refl ≅ prf p` left the meta store cyclic (a meta reachable from its
-- own solution through another meta's discarded argument), and the
-- termination checker's `recursive` walk instantiated metas into fresh
-- terms on every visit, so on a NON-recursive function it never ended.
-- The oracle runs ragda under a timeout; a hang is reported as an
-- OVER-REJECT (exit 124).
module AccNoHangCyclicMetaStore where

postulate
  A : Set
  P : A → Set

data _≅_ {x : A}(p : P x) : ∀ {y} → P y → Set where
  refl : p ≅ p

data _≡_ (x : A) : A → Set where
  refl : x ≡ x

data Any (x : A) : Set where
  here : P x → Any x

it : ∀ {x : A} → Any x → A
it {x} (here _) = x

prf : ∀ {x : A}(p : Any x) → P (it p)
prf (here px) = px

foo : (x : A) (p : Any x) → (f : ∀ {y} → it p ≡ y → P y) → f refl ≅ prf p → Set₁
foo x p f q = Set
