module RejProjLikePostponed where
-- Fail/Issue199's shape: `foo`'s clause is stuck on the meta `_T`, so its
-- definition stays a CheckFunDef constraint; the block's makeProjection
-- then makes the clause-less `foo` projection-like (argument `l`), and the
-- retry must check it again as an ordinary definition.
data D (A : Set) : Set where

data P {A : Set} : {T : Set → Set} → T A → Set where
 p : ∀ d → P {_} {D} d

foo : ∀ {A} {l : D A} → P l → Set₁
foo (p _) = Set
