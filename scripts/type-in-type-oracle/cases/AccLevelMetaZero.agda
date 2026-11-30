{-# OPTIONS --type-in-type #-}
module AccLevelMetaZero where
open import Agda.Primitive
-- Issue1764 / TypeInTypeAndUnivPoly: an unconstrained level meta is
-- eta-expanded to 0 under --type-in-type (MetaVars.hs:747-757).
record Σ {a b} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
  constructor _,_
  field fst : A
        snd : B fst
fst′ : ∀ {A B} → Σ A B → A
fst′ x = Σ.fst x
id : ∀ {a} {A : Set a} → A → A
id x = x
test = id Set
