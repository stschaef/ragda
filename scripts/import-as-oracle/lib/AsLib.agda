-- The module every case in this suite imports.  Deliberately nothing but
-- postulates and one submodule: what is under test is which *names* an
-- `import ... as ...` puts in scope, so the library must contribute no
-- type-checking obligation of its own that could reject a case for an
-- unrelated reason.
module AsLib where

postulate
  A   : Set
  foo : A
  bar : A

module Inner where
  postulate baz : A
