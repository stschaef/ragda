module Re where
-- Re-exports Syn, and both of its overloaded synonyms, publicly.
open import Syn public
open OnList public
open OnVec public

pattern four = suc three

headV : ∀ {A n} → Vec A (suc n) → A
headV (cons x _) = x
