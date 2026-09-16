-- Shared by the `Last` and `Mid` families.
--
-- `D` is declared here and *defined* by the body, so every body is a
-- `data D where ...` definition completing a signature.  `Disc` is the
-- discriminator: it is declared before `D`'s definition so that a constructor
-- type is allowed to mention it, and its clauses in `tails/*.inc` send one
-- constructor to `Unit` and another to `Empty`.  That is what makes a
-- reference to the *wrong* constructor visible: both `a` and `b` have type
-- `D`, so without the discriminator a mis-resolution between them would
-- typecheck exactly as well as the right one.

data Unit : Set where
  unit : Unit

data Empty : Set where

data D : Set
Disc : D → Set
