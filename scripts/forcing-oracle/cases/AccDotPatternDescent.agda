-- Succeed/TerminationInductionInduction's shape.  chooseFlex solves the
-- constructor's forced `Γ'` with the user's `Γ`, so `Π`'s first argument is
-- a dot pattern `.Γ`; the call `f Γ` from `g` is a structural descent only
-- once parseDotP (Termination/TermCheck.hs:753) reads that dot back as the
-- variable it is.
module AccDotPatternDescent where

mutual
  data Cxt : Set where
    ε    :  Cxt
    _,_  :  (Γ : Cxt) (A : Ty Γ) → Cxt

  data Ty : (Γ : Cxt) → Set where
    u  :  ∀ Γ → Ty Γ
    Π  :  ∀ Γ (A : Ty Γ) (B : Ty (Γ , A)) → Ty Γ

mutual
  f : Cxt → Cxt
  f ε        =  ε
  f (Γ , T)  =  (f Γ , g Γ T)

  g : ∀ Γ → Ty Γ → Ty (f Γ)
  g Γ (u .Γ)      =  u (f Γ)
  g Γ (Π .Γ A B)  =  Π (f Γ) (g Γ A) (g (Γ , A) B)
