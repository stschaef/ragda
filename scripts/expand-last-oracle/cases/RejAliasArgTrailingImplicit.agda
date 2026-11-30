module RejAliasArgTrailingImplicit where

data N : Set where
  z : N
  s : N → N

c : {n : N} → N
c {n} = s n

pair : {A : Set} → A → A → A
pair x y = x

-- Only the alias's top-level application `pair c c` is DontExpandLast; each
-- `c` is checked by `checkExpr'` under ExpandLast, becomes `c {_n}`, and
-- `_n` is never solved.  Leaking DontExpandLast into the arguments would
-- instead give `A := {n : N} → N` and accept.
h : _
h = pair c c
