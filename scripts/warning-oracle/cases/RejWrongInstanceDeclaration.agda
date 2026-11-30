module RejWrongInstanceDeclaration where

-- The twin: the ignored instance must not be a candidate.
module M {A : Set} (P : A → Set) where

  instance
   postulate
    forbidden : {x : A} → P x

postulate
  B : Set
  b : B
  Q : B → Set

open M Q

it : {X : Set} {{x : X}} → X
it {{x}} = x

_ : Q b
_ = it
