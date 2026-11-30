module AccMissingFieldEmptyDomParam where

data ⊥ : Set where

record Iso (A B : Set) : Set where
  field
    fun : A → B
    inv : B → A

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

open Iso

-- Cubical.Data.Sigma.Properties' ΣEmptyIso, cut down.
module _ (A : ⊥ → Set) where
  ΣEmptyIso : Iso (Σ ⊥ A) ⊥
  fun ΣEmptyIso (* , _) = *
