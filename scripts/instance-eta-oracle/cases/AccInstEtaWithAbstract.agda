{-# OPTIONS --prop #-}
-- 1lab Data.Nat.DivMod's is-divmod: the with-expression's instance meta is
-- solved by instance search (the local instance) while its field meta is
-- eta-expanded, and etaExpandMetaTCM's assignTerm' then replaces that
-- solution with the singleton inhabitant `pos ttˢ` (MetaVars.hs:674),
-- which is what the goal has, so with-abstraction finds it.
module AccInstEtaWithAbstract where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record ⊤ˢ : Prop where
  constructor ttˢ

record Pos (n : Nat) : Set where
  constructor pos
  field
    is : ⊤ˢ

instance
  P-suc : ∀ {n} → Pos (suc n)
  P-suc = pos ttˢ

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
