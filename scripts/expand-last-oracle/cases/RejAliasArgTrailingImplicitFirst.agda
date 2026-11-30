module RejAliasArgTrailingImplicitFirst where

data N : Set where
  z : N
  s : N → N

c : {n : N} → N
c {n} = s n

pair : {A : Set} → A → A → A
pair x y = x

-- As RejAliasArgTrailingImplicit, with only the first argument implicit-
-- headed: `c` must become `c {_n}` with `_n` unsolved.  Leaking
-- DontExpandLast into the arguments gives `A := {n : N} → N` and then
-- `λ {n} → z` for the second argument, which checks.
h : _
h = pair c z
