module AccRewriteVar where

open import RMBase

-- The twin: the same rewrite with the argument given.
f : ∀ x → P x
f x rewrite bla x = p
