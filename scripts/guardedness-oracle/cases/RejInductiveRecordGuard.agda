-- The same question one step further in: a recursive call under an
-- **inductive record** constructor.
--
-- `TermCheck.hs:1181` walks three tests before it grants guardedness — is it
-- `♯`; is it a data constructor; is it a record constructor whose
-- `_recInduction` is `CoInductive` — and only then asks `targetElem`.  This
-- case is the third test: `mk` is a record constructor, and its record is
-- `inductive`, so it must not guard.
--
-- A port that read "record constructor" and stopped there, or that read
-- `RecordData::induction`'s `None` as coinductive, accepts `bad = mk bad`,
-- a non-terminating closed term.
{-# OPTIONS --guardedness #-}
module RejInductiveRecordGuard where

record Box : Set where
  inductive
  constructor mk
  field
    un : Box

bad : Box
bad = mk bad
