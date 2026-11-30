module AccSharpPostulateWithoutFlat where

-- Before FLAT is bound `♯_` is an ordinary postulate (Fail/WrongSharpArity's
-- `sharp1`), and so is any use of it.

postulate
  ∞  : ∀ {a} (A : Set a) → Set a
  ♯_ : ∀ {a} {A : Set a} → A → ∞ A
  ♭  : ∀ {a} {A : Set a} → ∞ A → A

{-# BUILTIN INFINITY ∞  #-}
{-# BUILTIN SHARP    ♯_ #-}

sharp1 : Set → ∞ Set
sharp1 = ♯_

sharp2 : Set → ∞ Set
sharp2 A = ♯ A
