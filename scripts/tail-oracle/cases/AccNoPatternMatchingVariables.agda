{-# OPTIONS --no-pattern-matching #-}
module AccNoPatternMatchingVariables where

open import Agda.Builtin.Equality

id : {A : Set} (x : A) → A
id x = x

const : {A B : Set} → A → B → A
const x _ = x

_ : {A : Set} (a : A) → const (id a) a ≡ a
_ = λ a → refl
