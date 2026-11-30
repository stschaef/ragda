{-# OPTIONS --prop #-}
-- 1lab Data.Nat.Properties' shape.  At `1 ≤ suc x` the local instance and
-- `Leq-suc-suc ⦃ ?i ⦄` both fit.  `?i : 0 ≤ x` is an instance meta of a
-- singleton record type, so `newInstanceMetaCtx`'s `etaExpandMetaSafe`
-- solves it at once (MetaVars.hs:265); the candidate then has no fresh meta
-- and `dropSameCandidates` identifies it with the local one.
module AccInstEtaDropSame where
open import Agda.Builtin.Nat

record ⊤ˢ : Prop where
  constructor ttˢ

record _≤_ (x y : Nat) : Set where
  constructor lift
  field
    lower : ⊤ˢ

instance
  Leq-suc-suc : ∀ {x y} → ⦃ x ≤ y ⦄ → suc x ≤ suc y
  Leq-suc-suc = lift ttˢ

  Leq-zero : ∀ {x} → 0 ≤ x
  Leq-zero = lift ttˢ

f : ∀ x ⦃ _ : 1 ≤ x ⦄ → Nat → Nat
f (suc x) zero = zero
f (suc x) (suc n) = f (suc x) n
f zero n = n
