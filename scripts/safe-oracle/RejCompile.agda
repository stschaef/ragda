-- A COMPILE pragma under --safe, in an ordinary user module.  `agda` 2.9.0
-- answers [PragmaCompiled] / exit 42, and so must this port: the builtin
-- exemption that lets Agda/Primitive/Cubical.agda carry six of these must
-- not reach a file that is not a builtin module.
--
-- There is no Acc sibling; see the header of scripts/safe-oracle.sh.  What
-- keeps this case from passing for the wrong reason is
-- crates/agda-cli/tests/exit_codes.rs, which checks the *error name* and
-- pins the exempted and non-exempted paths against each other.
{-# OPTIONS --safe #-}
module RejCompile where

data Bool : Set where
  true false : Bool

{-# COMPILE GHC Bool = data Bool (True | False) #-}
