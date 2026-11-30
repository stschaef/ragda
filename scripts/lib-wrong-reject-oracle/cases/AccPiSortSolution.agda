-- stdlib Function.Properties Π↔Π: checkSolutionSort compares the stuck
-- PiSort of a speculative {x : _} → _ with a rigid small sort
-- (piSortEquals), solving the domain sort before pruning (MetaVars.hs:901).
module AccPiSortSolution where

record Inv (A : Set) (B : Set) : Set where
  constructor mkInv
  field to : A → B
        from : B → A

_↔_ : Set → Set → Set
A ↔ B = Inv A B

mk : {A B : Set} → (A → B) → (B → A) → A ↔ B
mk = mkInv

postulate A : Set

t : {B : A → Set} → ((x : A) → B x) ↔ ({x : A} → B x)
t = mk (λ f {x} → f x) (λ f _ → f)
