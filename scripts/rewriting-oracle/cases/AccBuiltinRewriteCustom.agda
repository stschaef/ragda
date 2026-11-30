{-# OPTIONS --rewriting #-}
-- A user relation Δ → A → A → Set is a legal rewrite relation.
module AccBuiltinRewriteCustom where
postulate
  _~_ : {A : Set} → A → A → Set
{-# BUILTIN REWRITE _~_ #-}
