-- Fail/Issue878, verbatim but for the module name.  agda: UnsolvedConstraints.
-- ragda reported UnequalTerms: the assignment `_r.P := args.P a` made inside
-- a comparison that blockOnError postponed was not rewound, and woke
-- `_r.P tt = ⊤` into a failure.  ragda now refuses it (86), because
-- UnsolvedConstraints is not in agda-cli's vetted table.
module RejIssue878 where

data _==_ {A : Set} (a : A) : A → Set where
  idp : a == a

data ⊤ : Set where
  tt : ⊤

record args : Set₁ where
  field
    P : ⊤ → Set
    g : (b : ⊤) → P b

module _ (r : args) where
  open args r

  postulate
    ext : ∀ b → P b

module _ {r : args} where
  open args r

  postulate
    β-r : ∀ b → ext r b == g b

a : args
a = record {P = λ x → (⊤ → ⊤); g = λ x → λ c → tt}

err : ext a tt tt == tt
err = β-r tt
-- WAS: __IMPOSSIBLE__ in Conversion.hs
