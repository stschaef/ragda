-- Helper (not a row): instance-heavy records in the standard library's and
-- agda-prelude's shape: superclass fields, `open R {{...}}`, instances that
-- take instance arguments, literal overloading, do-notation.
module Smoke.Instances where

open import Smoke.Base
open import Agda.Builtin.FromNat public

private
  variable
    a b : Level
    A B C : Set a

instance
  Number-ℕ : Number ℕ
  Number-ℕ .Number.Constraint _ = ⊤
  Number-ℕ .Number.fromNat    n = n

record Semigroup (A : Set a) : Set a where
  infixr 6 _<>_
  field
    _<>_ : A → A → A

open Semigroup {{...}} public

record Monoid (A : Set a) : Set a where
  field
    overlap {{super}} : Semigroup A
    mempty            : A

open Monoid {{...}} public

mconcat : {{Monoid A}} → List A → A
mconcat []       = mempty
mconcat (x ∷ xs) = x <> mconcat xs

instance
  Semigroup-ℕ : Semigroup ℕ
  Semigroup-ℕ ._<>_ = _+ℕ_

  Monoid-ℕ : Monoid ℕ
  Monoid-ℕ .mempty = 0

  Semigroup-List : Semigroup (List A)
  Semigroup-List ._<>_ []       ys = ys
  Semigroup-List ._<>_ (x ∷ xs) ys = x ∷ (xs <> ys)

  Monoid-List : Monoid (List A)
  Monoid-List .mempty = []

  Semigroup-× : {{Semigroup A}} → {{Semigroup B}} → Semigroup (A × B)
  Semigroup-× ._<>_ (x , y) (x′ , y′) = (x <> x′) , (y <> y′)

  Monoid-× : {{Monoid A}} → {{Monoid B}} → Monoid (A × B)
  Monoid-× .mempty = mempty , mempty

  Semigroup-Maybe : {{Semigroup A}} → Semigroup (Maybe A)
  Semigroup-Maybe ._<>_ nothing  y        = y
  Semigroup-Maybe ._<>_ (just x) nothing  = just x
  Semigroup-Maybe ._<>_ (just x) (just y) = just (x <> y)


record RawFunctor (F : Set a → Set a) : Set (suc a) where
  infixl 4 _<$>_
  field
    _<$>_ : (A → B) → F A → F B

open RawFunctor {{...}} public

record RawMonad (M : Set a → Set a) : Set (suc a) where
  infixl 1 _>>=_ _>>_
  field
    overlap {{functor}} : RawFunctor M
    return              : A → M A
    _>>=_               : M A → (A → M B) → M B

  _>>_ : M A → M B → M B
  m >> k = m >>= λ _ → k

open RawMonad {{...}} public

instance
  Functor-Maybe : RawFunctor {a} Maybe
  Functor-Maybe ._<$>_ f nothing  = nothing
  Functor-Maybe ._<$>_ f (just x) = just (f x)

  Monad-Maybe : RawMonad {a} Maybe
  Monad-Maybe .return         = just
  Monad-Maybe ._>>=_ nothing  k = nothing
  Monad-Maybe ._>>=_ (just x) k = k x

  Functor-List : RawFunctor {a} List
  Functor-List ._<$>_ f []       = []
  Functor-List ._<$>_ f (x ∷ xs) = f x ∷ (f <$> xs)

pred? : ℕ → Maybe ℕ
pred? zero   = nothing
pred? (1+ n) = just n

-- do-notation through the instance, with a pattern-matching bind.
pred² : ℕ → Maybe (ℕ × ℕ)
pred² n = do
  m      ← pred? n
  just k ← return (pred? m)
    where nothing → nothing
  return (m , k)

sum : List ℕ → ℕ
sum = mconcat

total : ℕ × List ℕ
total = mconcat ((1 , 1 ∷ []) ∷ (2 , 2 ∷ []) ∷ (3 , 3 ∷ []) ∷ [])
