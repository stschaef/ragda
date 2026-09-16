-- A REFUTABLE pattern bind in a `do` block with NO `where` clause.
--
-- The brief that asked for this suite's `do` rows said pattern binds go
-- through "a MonadFail-ish path".  They do not, and `Agda.Syntax.DoNotation`
-- has no such thing: `matchingBind` builds a pattern lambda whose clauses are
-- the bind's pattern plus whatever the `where` block supplied, and that is
-- the end of it.  With no `where` block the generated lambda simply does not
-- cover `nothing`, and the obligation is discharged by the ORDINARY coverage
-- check on the generated definition.
--
-- So this row is `[CoverageIssue]` under `agda` 2.9.0 -- measured, it names
-- `.extendedlambda0` and the missing case in as many words -- and it is the
-- row that says this port routes the pattern lambda through coverage rather
-- than inventing a fallback for it.  A port that desugared the bind to
-- anything total (a `nothing` default, a `MonadFail`, a catch-all clause)
-- accepts this file.
module RejDoRefutableNoWhere where

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

data Tag : Set where
  a : Tag

_>>=_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing >>= _ = nothing
just x  >>= f = f x

test : Maybe Tag
test = do
  just y ← just (just a)
  just y
