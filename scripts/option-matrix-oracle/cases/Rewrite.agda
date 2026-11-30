{-# OPTIONS --rewriting #-}
module Rewrite where

open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

plus0 : (n : Nat) → n + 0 ≡ n
plus0 zero    = refl
plus0 (suc n) = cong suc (plus0 n)
{-# REWRITE plus0 #-}

test : (n : Nat) → n + 0 ≡ n
test n = refl
