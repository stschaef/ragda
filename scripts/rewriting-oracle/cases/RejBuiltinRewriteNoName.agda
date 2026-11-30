{-# OPTIONS --rewriting #-}
-- Fail/Issue6011: upstream's reduce turns the under-applied P into
-- λ A B → A, so getQNameFromTerm finds no name: Invalid rewrite relation.
module RejBuiltinRewriteNoName where
P : Set → Set → Set
P A B = A
{-# BUILTIN REWRITE P #-}
