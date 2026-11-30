-- Helper for AccCacheReduceDefs: the definitions live in an imported
-- module, so their terms are persistent (memoisable) when it is checked.
module AccCacheLib where

open import Agda.Primitive

z : Level
z = lzero

z1 : Level
z1 = lsuc lzero

data _⊎_ {a b} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

private
  variable
    f g : Level
    A B : Set f

record RF (F : Set f → Set g) : Set (lsuc f ⊔ g) where
  field fmap : (A → B) → F A → F B

record R (F : Set f → Set g) : Set (lsuc f ⊔ g) where
  field
    rf : RF F
    pure : A → F A
  open RF rf public

module N {a} (A : Set a) (b : Level) where
  S : Set (a ⊔ b) → Set (a ⊔ b)
  S B = A ⊎ B
  r : R S
  r = record { rf = record { fmap = λ { h (inj₁ a) → inj₁ a ; h (inj₂ x) → inj₂ (h x) } } ; pure = inj₂ }
