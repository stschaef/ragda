{-# OPTIONS --prop #-}
-- Twin of AccInstEtaWithAbstract with a record that is not a singleton:
-- the with-expression keeps the local instance, the goal has `P-suc`'s
-- value, nothing is abstracted, and the clause does not check.
module RejInstEtaWithAbstract where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record ⊤ˢ : Prop where
  constructor ttˢ

record Pos (n : Nat) : Set where
  constructor pos
  field
    is : ⊤ˢ
    k : Nat

instance
  P-suc : ∀ {n} → Pos (suc n)
  P-suc = pos ttˢ 0

record DM (a : Nat) : Set where
  constructor dm
  field
    q : Nat
    p : a ≡ q

postulate dp : (a b : Nat) ⦃ _ : Pos b ⦄ → DM a

_/_ : Nat → Nat → Nat
a / zero = zero
a / suc b = DM.q (dp a (suc b))

lemma : ∀ x y ⦃ _ : Pos y ⦄ → x ≡ x / y
lemma x (suc y) with dp x (suc y)
... | dm q p = p
lemma x zero = magic
  where postulate magic : ∀ {A : Set} → A
