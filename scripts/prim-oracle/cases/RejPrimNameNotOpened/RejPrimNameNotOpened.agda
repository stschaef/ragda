module RejPrimNameNotOpened where

-- THE soundness pin for this change.  The implicit import's using-list is
-- `(Prop; Set; SSet)` and nothing more, so `Level` must NOT be in scope here
-- even though `Agda.Primitive` is now a module this file can name.  Binding
-- the module name must not bind its contents.
postulate F : Level → Set
