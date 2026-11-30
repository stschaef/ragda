{-# OPTIONS --guarded #-}
-- Infective, not coinfective: a --guarded module may import one without it.
module AccImportPlainFromGuarded where

open import LibPlain

x : B
x = t
