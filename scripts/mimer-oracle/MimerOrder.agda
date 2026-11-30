module MimerOrder where

data Bool : Set where
  false true : Bool

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

g0 : Maybe Bool
g0 = {!!}

g1 : Nat → Nat → Nat
g1 = {!!}

g2 : Bool × Nat → Nat × Bool
g2 = {!!}

g3 : (A : Set) → A → List A
g3 = {!!}

g4 : Maybe (Maybe Bool)
g4 = {!!}

g5 : List Bool → Nat → List Bool
g5 = {!!}

g6 : {A B : Set} → (A → B) → Maybe A → Maybe B
g6 f x = {!!}

data ⊥ : Set where

g7 : ⊥ → Nat
g7 = {!!}

g8 : Set → ⊥ → Bool
g8 = {!!}

g9 : {A : Set} → A → ⊥ → A
g9 = {!!}

g10 : Maybe ⊥ → Bool
g10 = {!!}

record ⊤ : Set where

record P : Set where
  field
    pa : Bool
    pb : ⊤

g11 : ⊤
g11 = {!!}

g12 : Bool → P
g12 = {!!}

g13 : Maybe P
g13 = {!!}
