{-# OPTIONS --rewriting #-}
module AccAbstractHeadRule where
-- Outside its block `plus` is an AbstractDefn (getConstInfo, Signature.hs
-- alwaysMakeAbstract); unfoldDefinitionStep's catch-all arm still hands it
-- to its rewrite rules (Reduce.hs:758-773 with no clauses).
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
abstract
  plus : Nat → Nat → Nat
  plus x y = x + y
postulate x+0 : ∀ x → plus x 0 ≡ x
{-# REWRITE x+0 #-}
t : ∀ {x} → plus x 0 ≡ x
t = refl
