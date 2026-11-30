module WTDeprecated (A : Set₁) where

-- Helper (not a row): a parameterised module that warns on import.
{-# WARNING_ON_IMPORT "Deprecated module" #-}
postulate a : A
