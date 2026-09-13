-- An **erased** record's expression, used in a non-erased setting.
--
-- This row exists because porting the `A.Rec` arm of `checkExpr` created a
-- wrong accept, and this is the file that caught it.  `record @0 R` is
-- `test/Fail/Erased-record-2` minus its `{-# OPTIONS --erasure #-}` line; the
-- pragma is dropped on purpose, because this port refuses `--erasure`
-- outright (exit 86) and the refusal would hide the question.
--
-- What went wrong: `check_sig` records `Quantity0` on `R`'s `Definition` from
-- the `@0`, and `check_rec_body`'s two `add_definition` calls then overwrote
-- it with `default_modality()`.  Nothing downstream could tell an erased
-- record from an ordinary one, `checkRecordExpression`'s `RecordIsErased`
-- guard had nothing to test, and the file exited **0**.
--
-- `agda` 2.9.0 rejects it as `[AttributeKindNotEnabled]` (erasure attributes
-- need `--erasure`); with the pragma restored it rejects the same expression
-- as `[RecordIsErased]`.  Either way: rejected.
module RejRecErased where

record @0 R : Set₂ where
  field
    x : Set₁

r : R
r = record { x = Set }
