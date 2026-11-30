-- AccLetAsPattern's g at a type the as-bound component does not have.
module RejLetAsPatternType where

open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

P : Set
P = Σ Nat (λ n → Σ Nat (λ m → n ≡ m))

g : (u : P) → fst u ≡ suc (fst (snd u))
g u = let (n , q@(m , e)) = u in snd q
