-- `compareMetas` on one meta with non-variable arguments falls back to
-- `runPureConversion (compareElims …)` (Conversion.hs:804-822): `_P _m =<
-- _P false` must block as a whole, not park `_m = false` and succeed.
--
-- Here `refl` then solves `_m := true` and `_P := λ _ → Unit`, and the
-- postponed `Unit =< Unit` holds.  With only "don't assign metas" in the
-- fallback, the parked `_m = false` met `_m := true` and this was an
-- OVER-REJECT (UnequalTerms).  It is also what kept Fail/Issue3340's `_f.P`
-- out of the constrained metas.
module AccSameMetaPure where

data Bool : Set where
  true  : Bool
  false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

data Eq {A : Set₁} (x : A) : A -> Set where
  refl : Eq x x

data EqB (x : Bool) : Bool -> Set where
  reflB : EqB x x

postulate
  g : {P : Bool -> Set} {m : Bool} -> (P m -> P false) -> EqB m true ->
      Eq P (\ _ -> Unit) -> Set

x : Set
x = g (\ z -> z) reflB refl
