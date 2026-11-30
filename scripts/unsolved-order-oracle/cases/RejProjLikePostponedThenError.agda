module RejProjLikePostponedThenError where
-- RejProjLikePostponed, then a later hard error: agda carries `foo`'s
-- constraint on and reports the later error first.
data D (A : Set) : Set where

data P {A : Set} : {T : Set → Set} → T A → Set where
 p : ∀ d → P {_} {D} d

foo : ∀ {A} {l : D A} → P l → Set₁
foo (p _) = Set

data N : Set where
  z : N

bad : N
bad = Set
