-- Succeed/Issue383b.  Inverting `Env` gives `_Γ := _Γ' x ▻ _σ' x`; the
-- occurs check must prune `x` from `_Γ'` *before* `_σ'`, whose type
-- `(x : U) → Env (_Γ' x) → U` only stops depending on `x` once `_Γ'` is
-- pruned.  Upstream's `occurs` traverses left to right.
module AccPruneLeftToRight where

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
  σ : Env Δ → U
  δ : U → Env (Δ ▻ σ)

data Foo : (Γ : Ctxt) → (U → Env Γ) → Set where
  foo : Foo _ δ
