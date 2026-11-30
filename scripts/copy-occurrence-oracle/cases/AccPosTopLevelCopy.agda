-- A top-level module application (the copy's own telescope is empty), used
-- in a mutual function body.
module AccPosTopLevelCopy where

data ⊥ : Set where

module M (Unused : Set) where
  data List (A : Set) : Set where
    []  : List A
    _∷_ : A → List A → List A

module L = M ⊥

data Rose : Set
Roses : Set

data Rose where
  rose : Roses → Rose

Roses = L.List Rose
