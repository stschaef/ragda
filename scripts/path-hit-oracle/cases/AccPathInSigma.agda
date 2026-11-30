{-# OPTIONS --cubical #-}
module AccPathInSigma where

open import Agda.Primitive.Cubical public
open import Agda.Builtin.Cubical.Path public
open import Agda.Builtin.Sigma public

postulate A : Set

fib : A → Set
fib y = Σ A (λ x → x ≡ y)

t1 : (y : A) (z : fib y) → z .fst ≡ y
t1 y z = λ i → z .snd i

t2 : (y : A) (z : fib y) → z .snd i1 ≡ y
t2 y z = λ i → y

t3 : (y : A) (z : fib y) → PathP (λ i → z .snd (primINeg i) ≡ y) (λ j → z .snd (primIMax i1 j)) (λ j → z .snd j)
t3 y z = λ i j → z .snd (primIMax (primINeg i) j)
