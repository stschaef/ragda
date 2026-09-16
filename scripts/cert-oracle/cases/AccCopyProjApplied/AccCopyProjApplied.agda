-- A record module applied to the record value itself, so the copied
-- projection is not a projection any more.
--
-- `record R (A : Set)` generates a module whose telescope is `{A : Set}
-- (r : R A)`, so `module Mk = R {Bool} (mkR true)` supplies `projIndex` many
-- arguments and `copy_def_`'s `new_proj` is `Nothing`.  Upstream
-- (`Monad/Signature.hs:783`) dispatches the clause body on the **original**
-- being a projection, not on the copy still being one, and emits
-- `projDropParsApply p ProjSystem rel ts'` -- which `dropCommon` reduces to
-- `(\ r -> r .p) (mkR true)`, i.e. `true`.  This port dispatched on both being
-- `Some` and emitted `Def R.p [Bool, mkR true]`, and this port's field
-- projections have no clauses, so that is irreducibly stuck: it exited 42 with
-- `[UnequalTypes]` where `agda` 2.9.0 exits 0.
--
-- `T` is the discriminator: the row passes only if `Mk.p` reduces *and*
-- reduces to the field of the right record value.  `RejCopyProjApplied` is the
-- swapped sibling.
module AccCopyProjApplied where

%PRELUDE%

record R (A : Set) : Set where
  constructor mkR
  field p : A
open R

module Mk = R {Bool} (mkR true)

w : T Mk.p
w = unit
