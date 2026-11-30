-- `UnifyStuck` is a *soft* SplitError (Rules/LHS.hs:1517, "Unclear
-- situation.  Try next split."): the first split, `refl : fsuc n i ≅ fsuc m j`,
-- is stuck on the heterogeneous `i : Fin n =?= j : Fin m`; the second,
-- `refl : n ≡ m`, solves `m := n`, after which the first one goes through.
-- Upstream's Succeed/Issue1411-2.  Before the certificate in
-- `rules::lhs::unify::incomplete_at` every stuck search was a hard refusal.
module AccStuckTryNextSplit where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data _≡_ {A : Set} (x : A) : A -> Set where
  refl : x ≡ x

data Fin : Nat -> Set where
  fzero : (n : Nat) -> Fin (suc n)
  fsuc  : (n : Nat) -> (i : Fin n) -> Fin (suc n)

data _≅_ {A : Set} (a : A) : {B : Set} (b : B) -> Set where
  refl : a ≅ a

fails : ∀ n m (i : Fin n) (j : Fin m) -> fsuc n i ≅ fsuc m j -> n ≡ m -> i ≅ j
fails n .n i .i refl refl = refl
