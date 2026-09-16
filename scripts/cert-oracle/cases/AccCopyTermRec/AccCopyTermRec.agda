-- A genuinely *recursive* definition, terminating, reached through a module
-- copy -- the `Acc` half of the pair `RejCopyTermMasked` is the `Rej` half of.
--
-- Every function here is recursive, so `audit::acyclic` cannot discharge this
-- file: it can only pass through `audit::termination_ran`'s `Ran` route, over
-- a signature that contains a copy.  That is what makes it the row a blanket
-- `if d.copy { return None; }` flips, and the reason an all-`Rej` suite could
-- not tell that blanket from a working ledger.
--
-- `T (even (A.double (suc zero)))` is `T true = Unit` only if the copy
-- `A.double` actually reduces, so the row also fails if the honest stamp is
-- bought by making copies stop computing.
module AccCopyTermRec where

%PRELUDE%

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

module M (A : Set) where
  double : Nat → Nat
  double zero    = zero
  double (suc n) = suc (suc (double n))

even : Nat → Bool
even zero                = true
even (suc zero)          = false
even (suc (suc n))       = even n

module A = M Unit

w : T (even (A.double (suc zero)))
w = unit
