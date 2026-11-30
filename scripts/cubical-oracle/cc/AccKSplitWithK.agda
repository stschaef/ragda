-- `RejKSplitCC.agda` with `--with-K`, which `agda` 2.9.0 accepts.
--
-- The half of that pair an unconditional refusal cannot pass -- and the half
-- this port fails today, at exit 86, because `rules::lhs::unify`'s
-- `K_RULE_PORTED` is `false` and `Deletion` refuses under both settings.  The
-- suite reports it OVER-REJECT, and that report is the only thing standing
-- between "this port enforces `--cubical-compatible` here" and "this port
-- cannot do the split either way".
{-# OPTIONS --with-K #-}
module AccKSplitWithK where

data Unit : Set where
  unit : Unit

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

k : {A : Set} {x : A} → x ≡ x → Unit
k refl = unit
