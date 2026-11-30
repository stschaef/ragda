-- The twin of AccOccStronglyCatch.t2: a flexible occurrence is postponed,
-- not an error, so the first alternative succeeds and the answer is `true`.
module RejOccFlexibleSoft where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

abstract
  T : Set → Set
  T A = A

f : Bool → Set → Set
f true  X = Bool
f false X = Bool

constShape : Set → Set → Set
constShape A _ = A

vA : {X : Set} → X → Arg X
vA x = arg (arg-info visible (modality relevant quantity-ω)) x

_>>=_ : {A B : Set} → TC A → (A → TC B) → TC B
_>>=_ = bindTC

_>>_ : {A B : Set} → TC A → TC B → TC B
m >> k = bindTC m λ _ → k

infixl 1 _>>=_ _>>_

newMeta : Term → TC Term
newMeta = checkType unknown

`Set `Bool `true `false : Term
`Set   = agda-sort (lit 0)
`Bool  = def (quote Bool) []
`true  = con (quote true) []
`false = con (quote false) []

macro
  -- Does `t` unify with `constShape _A` (for a fresh `_A`)?
  isConst : Term → Term → TC ⊤
  isConst t hole =
    catchTC (newMeta `Set >>= λ A →
             unify t (def (quote constShape) (vA A ∷ [])) >>
             unify hole `true)
            (unify hole `false)

  -- The same question for `λ X → f _b X`, with `_b := true` afterwards.
  isConstBlocked : Term → TC ⊤
  isConstBlocked hole =
    catchTC (newMeta `Set >>= λ A →
             newMeta `Bool >>= λ b →
             unify (lam visible (abs "X" (def (quote f) (vA b ∷ vA (var 0 []) ∷ []))))
                   (def (quote constShape) (vA A ∷ [])) >>
             unify b `true >>
             unify hole `true)
            (unify hole `false)

t2 : isConstBlocked ≡ false
t2 = refl
