module RejCacheReduceDefsLevel where

open import AccCacheLib

data E : Set where e : E

module X = R (N.r E z1)

h : E ⊎ E
h = X.pure e
