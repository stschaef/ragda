{-# OPTIONS --no-eta-equality #-}
module RejNoEtaPair where
open import Agda.Builtin.Equality

record P : Set₁ where
  constructor _,_
  field fst snd : Set
open P

test : (p : P) → p ≡ (fst p , snd p)
test p = refl
