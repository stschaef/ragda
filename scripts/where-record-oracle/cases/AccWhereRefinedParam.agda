-- A documented OVER-REJECT, pinned on purpose.  Expect this row to read
-- `agda=ok (0) ragda=no (86)  OVER-REJECT` until `rules::lhs` grows the
-- missing case; the suite treats an over-rejection as information, not as a
-- failure, because it is the sound direction.
--
-- `RejWhereRefined` is the ⊥-proof that Agda issue #2897's guard exists to
-- stop.  It cannot be reached in this build, and this file is the measurement
-- of why: matching `is0` against `Is0 n` where `n` is a MODULE PARAMETER
-- refines `n := zero`, and this build's `rules::lhs` refuses every such
-- refinement with
--
--     unimplemented: index unification needs Deletion (the K rule),
--     which this build does not perform
--
-- long before `rules::decl`'s `check_where` is asked anything.  Real `agda`
-- 2.9.0 accepts this file (exit 0, measured).
--
-- The refusal is specific to module parameters, which is the whole point:
-- moving `n` out of the section and into `foo`'s own telescope --
--
--     foo : (n : Nat) → Is0 n → Nat
--     foo n is0 = zero
--
-- -- is accepted by `ragda` today, at exit 0.  Same datatype, same pattern,
-- same unification problem; only the binder moved.  So this row isolates one
-- gap and not a general weakness of index unification.
--
-- There is deliberately NO `where` block here.  The point of the file is the
-- refinement, and a `where` block would make a failure ambiguous between
-- `rules::lhs` and `rules::decl`.
module AccWhereRefinedParam where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Is0 : Nat → Set where
  is0 : Is0 zero

module M (n : Nat) where

  foo : Is0 n → Nat
  foo is0 = zero
