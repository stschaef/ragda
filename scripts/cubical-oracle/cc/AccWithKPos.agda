-- `RejTranspIxPos.agda` with one flag changed, and nothing else.
--
-- `--with-K` leaves `cubicalCompatibleOption` false, so `defineTranspIx` is
-- never run, `dataTranspIx` stays `Nothing`, and the occurrences in `B`'s index
-- telescope are never collected.  `agda` 2.9.0 exits 0.
--
-- This is the half of the pair that an unconditional refusal cannot pass: a
-- port that answered "no" to every `--cubical-compatible` data definition would
-- have to answer "no" here too, and here the right answer is "yes".
{-# OPTIONS --with-K #-}
module AccWithKPos where

mutual
  data A : Set where
    mk : B (λ x → x) → A

  data B : (f : A → A) → Set where
    b : B (λ x → x)
