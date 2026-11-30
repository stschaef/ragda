module RejInvalidCharacterLiteral where

open import Agda.Builtin.Char

-- A surrogate code point: `checkLiteral` raises InvalidCharacterLiteral,
-- which is in errorWarnings (ConcreteToAbstract.hs:433).
c : Char
c = '\xD800'
