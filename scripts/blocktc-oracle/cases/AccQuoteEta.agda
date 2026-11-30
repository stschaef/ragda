module AccQuoteEta where
open import BlockTCLib
-- quoteTC's `process` is instantiateFull, whose etaOnce (Reduce.hs:1629)
-- contracts `λ n → F n` to `F` before quoting.
postulate F : Nat → Set

isDef : Term → Bool
isDef (def _ []) = true
isDef _ = false

macro
  etaQ : Term → TC ⊤
  etaQ hole = quoteTC (λ (n : Nat) → F n) >>= λ v →
    quoteTC (isDef v) >>= unify hole

t : etaQ ≡ true
t = refl
