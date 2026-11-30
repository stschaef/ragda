module RejPiSortFromOnly where

record Inv (A : Set) (B : Set) : Set where
  constructor mkInv
  field from : B → A

_↔_ : Set → Set → Set
A ↔ B = Inv A B

mk : {A B : Set} → (B → A) → A ↔ B
mk = mkInv

postulate A : Set

t : {B : A → Set} → ((x : A) → B x) ↔ ({x : A} → B x)
t = mk (λ f _ → f)
