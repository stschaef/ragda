-- Twin of AccQuoteCopiedProjection: the parameter restored a second time
-- (pars ++ ps over a clause that already binds it) is not agda's answer.
module RejQuoteCopiedProjection where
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
    (arg (ai hidden) (var 1) ∷ arg (ai hidden) (var 1) ∷ arg (ai instance′) (var 0) ∷ [])
    (def (quote Show.show) (arg (ai hidden) unknown ∷ arg (ai visible) (var 0 []) ∷ []))
  ∷ [])
_ = refl
