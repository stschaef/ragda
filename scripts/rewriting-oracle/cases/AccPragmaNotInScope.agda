{-# OPTIONS --rewriting #-}
-- unambiguousConOrDef: an unbound name is a NotInScope warning and is dropped.
module AccPragmaNotInScope where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
{-# REWRITE no-such-rule #-}
