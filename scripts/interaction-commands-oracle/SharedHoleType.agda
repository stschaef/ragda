-- One `?` as the shared type of two postulates: one interaction point and
-- one sort meta (isType_'s issue #707 arm, Rules/Term.hs:167), and the
-- unsolved type metas are no calls for the termination audit
-- (TermCheck.hs:1212); test/interaction/Issue707.
module SharedHoleType where

postulate A B : {!!}
