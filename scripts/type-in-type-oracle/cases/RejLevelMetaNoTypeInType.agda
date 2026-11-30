module RejLevelMetaNoTypeInType where
open import Agda.Primitive
-- AccLevelMetaZero without --type-in-type: the level metas of A and B stay
-- unsolved.
record Σ {a b} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
  constructor _,_
  field fst : A
        snd : B fst
fst′ : ∀ {A B} → Σ A B → A
fst′ x = Σ.fst x
