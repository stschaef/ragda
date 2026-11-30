module RejSharpWithoutFlat where

-- Without FLAT there is no coinduction kit (coinductionKit'), so `♯_` is an
-- ordinary postulate and guards nothing: agda reports [TerminationIssue].

postulate
  ∞  : ∀ {a} (A : Set a) → Set a
  ♯_ : ∀ {a} {A : Set a} → A → ∞ A

{-# BUILTIN INFINITY ∞  #-}
{-# BUILTIN SHARP    ♯_ #-}

data D : Set where
  c : ∞ D → D

f : D
f = c (♯ f)
