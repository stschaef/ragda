-- getDefinition of a projection with stored clauses: the copy `show` made
-- by `open Show ⦃ ... ⦄` is a Function with funProjection and one clause,
-- quoted by quoteClause (Right p) (Quote.hs:206) like any projection.  The
-- expected value is agda 2.9.0's.
module AccQuoteCopiedProjection where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.String
open import Agda.Builtin.Sigma

record Show (A : Set) : Set where
  field
    show : A → String

open Show ⦃ ... ⦄ public

macro
  def! : Name → Term → TC ⊤
  def! n g = bindTC (getDefinition n) λ d → bindTC (quoteTC d) (unify g)

x : Definition
x = def! show

ai : Visibility → ArgInfo
ai v = arg-info v (modality relevant quantity-ω)

_ : x ≡ function
  (clause
    (("A" , arg (ai hidden) (agda-sort (lit 0))) ∷
     ("r" , arg (ai instance′) (def (quote Show) (arg (ai visible) (var 0 []) ∷ []))) ∷ [])
    (arg (ai hidden) (var 1) ∷ arg (ai instance′) (var 0) ∷ [])
    (def (quote Show.show) (arg (ai hidden) unknown ∷ arg (ai visible) (var 0 []) ∷ []))
  ∷ [])
_ = refl
