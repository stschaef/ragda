module IBase where

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

_+_ : Nat → Nat → Nat
zero  + n = n
suc m + n = suc (m + n)

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

pure : {A : Set} → A → Maybe A
pure = just

_<*>_ : {A B : Set} → Maybe (A → B) → Maybe A → Maybe B
just f <*> just a = just (f a)
_      <*> _      = nothing

empty : {A : Set} → Maybe A
empty = nothing

-- left-biased choice, so the nesting of a ⦇ e₁ | e₂ | e₃ ⦈ is observable
-- only through which `just` wins
_<|>_ : {A : Set} → Maybe A → Maybe A → Maybe A
just a  <|> _ = just a
nothing <|> m = m

infixl 4 _<*>_
infixr 3 _<|>_
infixl 6 _+_

one two three : Nat
one = suc zero
two = suc one
three = suc two

