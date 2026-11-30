module RejQuoteEta where
open import BlockTCLib
-- Twin of AccQuoteEta: the quoted term is `def F []`, not a lambda.
postulate F : Nat → Set

isDef : Term → Bool
isDef (def _ []) = true
isDef _ = false

macro
  etaQ : Term → TC ⊤
  etaQ hole = quoteTC (λ (n : Nat) → F n) >>= λ v →
    quoteTC (isDef v) >>= unify hole

t : etaQ ≡ false
t = refl
