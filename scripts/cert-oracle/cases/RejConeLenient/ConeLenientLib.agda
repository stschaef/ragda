module ConeLenientLib where

-- Ill-typed without `--type-in-type`, and this module does not ask for it.
-- `agda` reports [UnequalTerms]/[SetOmegaNotValidType] here whatever the
-- *importing* module asked for, because every module is checked under its own
-- options.  The importer below has the flag; if the cone were checked under
-- the importer's options this module would be admitted, which is the wrong
-- accept `crate::imports::Imported::options` exists to stop.
X : Set
X = Set
