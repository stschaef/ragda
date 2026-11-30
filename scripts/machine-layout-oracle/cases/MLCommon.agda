module MLCommon where

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
infix 4 _≡_

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ
{-# BUILTIN NATURAL ℕ #-}

data Bool : Set where
  true false : Bool

-- Literal against constructor patterns (immediate and big naturals).
isSuc : ℕ → Bool
isSuc 0 = false
isSuc (suc n) = true

pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

pred2 : ℕ → ℕ
pred2 (suc (suc n)) = n
pred2 _ = 0

-- A literal branch that fails deeper, then the constructor form's branch.
g : ℕ → Bool → Bool
g 1 false = true
g (suc n) b = false
g n b = true

-- Stuck matches must keep the constructors they split on.
postulate x : ℕ

k : Bool → ℕ → ℕ
k true zero = 0
k true (suc n) = 1
k false zero = 0
k false (suc n) = 1

-- Catch-alls after several splices.
c : ℕ → ℕ → ℕ
c (suc (suc a)) (suc b) = 1
c _ _ = 0

-- A function value applied again (an Apply frame).
sel : Bool → ℕ → ℕ → ℕ
sel true a b = a
sel false a b = b

app2 : (ℕ → ℕ → ℕ) → ℕ
app2 h = h 1 2

record P : Set where
  constructor _,_
  field fst snd : ℕ
open P public

swap : P → P
swap (a , b) = b , a

-- A thunk shared between two uses, forced through a projection.
dup : ℕ → P
dup n = (pred n , pred n)
