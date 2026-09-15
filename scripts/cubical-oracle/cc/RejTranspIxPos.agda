-- `--cubical-compatible` rejects a data definition that plain checking accepts.
--
-- `Rules/Data.hs:192` generates, for an *indexed* family `B`, the transport
-- constructor `transpX-B : (δ : Δ^I) (φ : I) → B (δ i0) → B (δ i1)`, and
-- `Positivity/OccurrenceAnalysis.hs:734` analyses it as one more constructor of
-- `B`.  That is the only thing that ever walks the *types of B's indices* for
-- occurrences: without it, `A` occurring to the left of an arrow in `B`'s index
-- type `A → A` contributes no edge at all.
--
-- So this file is the exact witness that the obligation is a *restriction* and
-- not bookkeeping.  `agda` 2.9.0 answers, naming the generated constructor:
--
--   B is not strictly positive, because it occurs
--   in the type of the constructor mk
--   in the definition of A, which occurs
--                         to the left of an arrow
--                         in the type of the constructor Pos.transpX-B
--                         in the definition of B.
--
-- Its twin `AccWithKPos.agda` is this file with `--with-K`, on which `agda`
-- exits 0.  Read the two together: a port that refused unconditionally would
-- pass this case and fail that one.
{-# OPTIONS --cubical-compatible #-}
module RejTranspIxPos where

mutual
  data A : Set where
    mk : B (λ x → x) → A

  -- `B`'s index type mentions `A` to the left of an arrow.  `b` itself carries
  -- no occurrence of `A`, which is the point: only `transpX-B` can see it.
  data B : (f : A → A) → Set where
    b : B (λ x → x)
