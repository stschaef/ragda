-- `as _` binds no alias, but `open` still opens.
module AccOpenAsUnderscore where
open import AsLib as _
q : A
q = foo
