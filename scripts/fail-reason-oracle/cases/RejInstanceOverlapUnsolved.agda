-- tag: UnsolvedConstraints
module RejInstanceOverlapUnsolved where

-- Two overlapping candidates: the instance constraint stays unsolved, and
-- so does its meta.  Both warnings have the meta's range, so the tie is
-- broken by the text: [UnsolvedConstraints] first (Ord TCWarning).

postulate
  C   : Set → Set → Set
  Int : Set

instance
  postulate
    CIa : {a : Set} → C Int a
    CaI : {a : Set} → C a Int

postulate
  f : {{_ : C Int Int}} → Set

x : Set
x = f
