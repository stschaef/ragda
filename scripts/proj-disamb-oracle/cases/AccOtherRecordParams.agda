-- `.snd` is overloaded between `Σ.snd` and `Σω.snd`.  Upstream's candidate
-- loop instantiates `Σω.snd`'s type at `Σ`'s *first two* parameters (the
-- levels `a`, `b`) before `guard (q == q')` drops it; the result is
-- ill-typed (`B (p .fst)` with `B := b`) but never forced.  ragda substitutes
-- eagerly and used to abort (SIGABRT, `applyE: Level cannot be eliminated`)
-- here.  Reduced from ccl `Cubical.Categories.LocallySmall.Category.Base`.
module AccOtherRecordParams where

open import Agda.Primitive

record Σ {a b} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
  constructor _,_
  field
    fst : A
    snd : B fst

record Σω (A : Setω) (B : A → Setω) : Setω where
  field
    fst : A
    snd : B fst

open Σ
open Σω

test : ∀ {A : Set} {B : A → Set} (p : Σ A B) → B (p .fst)
test p = p .snd
