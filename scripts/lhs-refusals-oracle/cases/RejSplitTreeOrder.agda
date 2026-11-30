module RejSplitTreeOrder where

-- Issue2964's function without copatterns, and its equation proved in a
-- separate definition, so it is the finished case tree that decides.  The
-- coverage checker's split tree splits on `x` before `refl` (`true` at `A`
-- cannot be split until `refl` makes `A` be `Bool`), so `f Bool false x refl`
-- is stuck.  A left-to-right tree (compile without compileWithSplitTree)
-- splits on the second argument first and reduces it to `false`.

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

f : (A : Set) → A → Bool → A ≡ Bool → Bool
f .Bool true true refl = true
f _     _    _    _    = false

rule : ∀ x → f Bool false x refl ≡ false
rule x = refl
