-- Shared prelude for the BUILTIN/COMPILE/FOREIGN oracle.  Spliced onto every
-- `bodies/X.body` by `scripts/builtin-pragma-oracle.sh`, so that an `Acc` case
-- and its `Rej` sibling differ in *nothing but the definition under test*.
--
-- Kept to two data types on purpose: `NATURAL` and `BOOL` are both already in
-- `Rules/Builtin.hs coreBuiltins` on this port, so nothing here is what any
-- case is measuring.  `Nat` gives the literal cases a second base type to be
-- wrong against; `Bool` gives the `COMPILE`/`FOREIGN` cases an in-scope,
-- in-module name to point at, which is what `Agda/Builtin/Bool.agda` does.

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

{-# BUILTIN NATURAL Nat #-}

data Bool : Set where
  false true : Bool

{-# BUILTIN BOOL  Bool  #-}
{-# BUILTIN TRUE  true  #-}
{-# BUILTIN FALSE false #-}
