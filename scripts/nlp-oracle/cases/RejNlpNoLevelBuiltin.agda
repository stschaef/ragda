-- Fail/Issue6168: a level argument with no BUILTIN LEVEL is NoBindingForBuiltin.
-- Andreas, 2022-10-06, issue #6168
-- Don't crash if BUILTIN LEVEL is missing, give a proper error.

{-# OPTIONS --no-load-primitives #-}

{-# BUILTIN PROP Prop #-}
{-# BUILTIN TYPE Type #-}
{-# BUILTIN STRICTSET SSet #-}

{-# BUILTIN PROPOMEGA Propω #-}
{-# BUILTIN SETOMEGA Typeω #-}
{-# BUILTIN STRICTSETOMEGA SSetω #-}

postulate IO : ∀ {a} → Type a → Type a

