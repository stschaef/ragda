-- With `open`, the directive applies to the *opening*: a hidden name is not
-- brought in unqualified.
module RejOpenImportAsHidden where
open import AsLib as L hiding (foo)
q : A
q = foo
