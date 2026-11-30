-- The error is raised while a type signature is checked, a declaration with
-- no undo scope of its own.  (test/Fail/Issue546.)
module RejSignature where

data ⊤ : Set where
  tt : ⊤

data I : Set where
  i : I

postulate
  P : I → Set
  Q : P i → Set

q : Q tt
q = tt
