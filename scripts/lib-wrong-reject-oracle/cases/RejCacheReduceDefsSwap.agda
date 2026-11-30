module RejCacheReduceDefsSwap where

open import AccCacheLib

data E : Set where e : E

module X = R (N.r E z)

h : E ⊎ (E ⊎ E)
h = X.pure e
