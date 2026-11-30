-- Helper (not a row): with-abstraction, `with … in`, rewrite, `using`,
-- telescope lets, pattern lets and where-modules, as library proofs use them.
module Smoke.With where

open import Smoke.Base
  using (ℕ; zero; 1+_; _+ℕ_; Bool; true; false; List; []; _∷_; _≡_; refl;
         Σ; _,_; _×_; proj₁; proj₂; Maybe; just; nothing; cong; sym; trans; ⊥; Level)

private
  variable
    a : Level
    A B : Set a
    m n : ℕ

infix 4 _≤?_
_≤?_ : ℕ → ℕ → Bool
zero   ≤? _      = true
1+ _   ≤? zero   = false
1+ m   ≤? 1+ n   = m ≤? n

filter : (A → Bool) → List A → List A
filter p []       = []
filter p (x ∷ xs) with p x
... | true  = x ∷ filter p xs
... | false = filter p xs

insert : ℕ → List ℕ → List ℕ
insert x []       = x ∷ []
insert x (y ∷ ys) with x ≤? y
... | true  = x ∷ y ∷ ys
... | false = y ∷ insert x ys

sort : List ℕ → List ℕ
sort []       = []
sort (x ∷ xs) = insert x (sort xs)

+-identityʳ : ∀ n → n +ℕ zero ≡ n
+-identityʳ zero   = refl
+-identityʳ (1+ n) rewrite +-identityʳ n = refl

+-suc : ∀ m n → m +ℕ 1+ n ≡ 1+ (m +ℕ n)
+-suc zero   n = refl
+-suc (1+ m) n = cong 1+_ (+-suc m n)

+-comm : ∀ m n → m +ℕ n ≡ n +ℕ m
+-comm zero   n = sym (+-identityʳ n)
+-comm (1+ m) n rewrite +-suc n m | +-comm m n = refl

-- `with … in`: the equation is kept and used in each branch.
filter-idem : (p : A → Bool) (xs : List A) → filter p (filter p xs) ≡ filter p xs
filter-idem p []       = refl
filter-idem p (x ∷ xs) with p x in eq
... | false = filter-idem p xs
... | true rewrite eq = cong (x ∷_) (filter-idem p xs)

-- Two scrutinees at once, the second depending on the first.
lookup? : List A → ℕ → Maybe A
lookup? []       _      = nothing
lookup? (x ∷ _)  zero   = just x
lookup? (_ ∷ xs) (1+ n) = lookup? xs n

both : List A → ℕ → ℕ → Maybe (A × A)
both xs i j with lookup? xs i | lookup? xs j
... | just x  | just y  = just (x , y)
... | just _  | nothing = nothing
... | nothing | _       = nothing

-- A let in a telescope, opening a module for the rest of the type.
module Pair (p : ℕ × ℕ) where
  l = proj₁ p
  r = proj₂ p

swap-sum : (p : ℕ × ℕ) (let open Pair p) → l +ℕ r ≡ r +ℕ l
swap-sum p = +-comm l r
  where open Pair p

-- A pattern let, and a where-module used from outside.
sum-diff : ℕ × ℕ → ℕ
sum-diff p = let (x , y) = p in go x y
  module SumDiff where
  go : ℕ → ℕ → ℕ
  go x zero   = x
  go x (1+ y) = 1+ (go x y)

go-zero : ∀ p x → SumDiff.go p x zero ≡ x
go-zero p x = refl

-- An irrefutable with and an absurd one.
head : (xs : List A) → (xs ≡ [] → ⊥) → A
head []      ne with () ← ne refl
head (x ∷ _) _  = x

uncurry′ : (A → B → ℕ) → A × B → ℕ
uncurry′ f p with (x , y) ← p = f x y
