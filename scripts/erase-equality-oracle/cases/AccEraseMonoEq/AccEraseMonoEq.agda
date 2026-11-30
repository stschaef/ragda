-- A Set-monomorphic BUILTIN EQUALITY: eqTel has three entries, not four,
-- so primEraseEquality's arity is 4 (`1 + size eqTel`), not 5.
module AccEraseMonoEq where

postulate
  A : Set
  a : A

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

{-# BUILTIN EQUALITY _≡_ #-}

primitive primEraseEquality : ∀ {A : Set} {x y : A} → x ≡ y → x ≡ y

test : (eq : a ≡ a) → primEraseEquality eq ≡ refl
test _ = refl
