module AccAliasTopNoExpand where

data N : Set where
  z : N
  s : N → N

idf : {A : Set} → A → A
idf x = x

-- `checkDontExpandLast`: the alias's own top-level application gets no
-- trailing implicit, so `k : {A : Set} → A → A` and `k {N}` is legal.
k : _
k = idf

use : N
use = k {N} z
