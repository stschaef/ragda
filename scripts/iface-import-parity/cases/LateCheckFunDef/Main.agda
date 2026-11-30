{-# OPTIONS --cubical #-}
module Main where

open import L

-- Cubical.Foundations.HLevels' `isSet-SetsIso`, cut down.  `f-p`'s copattern
-- clauses are blocked on the Σ family meta of its own type, so `checkFunDef`
-- is postponed (`CheckFunDef`) and resumed from the constraint solver while
-- the enclosing `where` block -- one mutual block with `T` -- is still being
-- checked.  Whether it is postponed depends on the order metas are solved
-- in, which differed between `L` checked from source and `L` read from its
-- image; the resumed definition then ran the whole block's termination check
-- early, saw the `cong _` metas still open, and refused: exit 0 cold, 86 warm.
module _ {ℓ ℓ'} {A : Set ℓ} {A' : Set ℓ'} (isSet-A : isSet A) (isSet-A' : isSet A') where

  T : (x y : Iso A A') (p₀ p₁ : x ≡ y) → Set _
  T x y p₀ p₁ = f-p i0 i0 ≡ f-p i0 i0
    where

     module X = Iso x
     module Y = Iso y

     f-p : ∀ i₁ → (Iso.fun (p₀ i₁) , Iso.inv (p₀ i₁)) ≡
                  (Iso.fun (p₁ i₁) , Iso.inv (p₁ i₁))
     fst (f-p i₁ i) a  = isSet-A' (X.fun a ) (Y.fun a ) (cong _ p₀) (cong _ p₁) i i₁
     snd (f-p i₁ i) a' = isSet-A  (X.inv a') (Y.inv a') (cong _ p₀) (cong _ p₁) i i₁
