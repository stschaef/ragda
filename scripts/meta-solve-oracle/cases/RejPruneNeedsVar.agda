-- As AccPruneLeftToRight, but the context really depends on the bound
-- variable (`τ u`), so `_Γ` has no solution that ignores it and pruning must
-- not make one up.
module RejPruneNeedsVar where

postulate
  Σ  : (A : Set) → (A → Set) → Set
  U  : Set
  El : U → Set

mutual

  data Ctxt : Set where
    _▻_ : (Γ : Ctxt) → (Env Γ → U) → Ctxt

  Env : Ctxt → Set
  Env (Γ ▻ σ) = Σ (Env Γ) λ γ → El (σ γ)

postulate
  Δ : Ctxt
  τ : U → Env Δ → U
  δ : (u : U) → Env (Δ ▻ τ u)

data Foo : (Γ : Ctxt) → (U → Env Γ) → Set where
  foo : Foo _ δ
