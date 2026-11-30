-- A file with **no recursion at all**, whose elaboration leaves a solved sort
-- meta behind.  `agda` accepts it; so must this port.
--
-- This is `~/agda/test/Succeed/Const.agda` reduced to the shape that matters.
-- `(const <$> x) <*> y` makes the elaborator insert `{A}`/`{B}` arguments
-- whose *sorts* are metas; they are solved by the time the termination
-- checker runs, but they are still `MetaS` nodes in the stored terms.
--
-- Before `RecCheck`'s `MetaS` arm followed the instantiation, `getDefs` gave
-- up on meeting one, `Mentions::Everything` made every name in the block
-- adjacent to every other, the acyclic block became a cyclic SCC, the
-- size-change analysis ran on it, and `ExtractCalls Sort` then gave up on the
-- *same* meta with `Incompleteness::UnsolvedMeta` -- exit 86 on a file with
-- no recursive call in it.
--
-- This row is the one that separates "narrowed the refusal" from "deleted the
-- refusal": every `Rej*` row beside it stays rejected.
module AccNonRecSortMeta where

postulate
  F     : Set → Set
  _<$>_ : {A B : Set} → (A → B) → F A → F B
  _<*>_ : {A B : Set} → F (A → B) → F A → F B

const : {A B : Set} → A → B → A
const a b = a

test : {A B : Set} → F A → F B → F A
test x y = (const <$> x) <*> y
