-- Fail/Issue6168a: levelType requires all four level builtins.
-- Andreas, 2022-10-11, issue #6168
-- Don't crash if BUILTIN LEVELZERO is missing, give a proper error.

{-# OPTIONS --no-load-primitives #-}

{-# BUILTIN PROP Prop #-}
{-# BUILTIN TYPE Type #-}
{-# BUILTIN STRICTSET SSet #-}

{-# BUILTIN PROPOMEGA Propω #-}
{-# BUILTIN SETOMEGA Typeω #-}
{-# BUILTIN STRICTSETOMEGA SSetω #-}

postulate
  Level : Type

{-# BUILTIN LEVEL Level #-}

postulate IO : ∀ {a} → Type a → Type a

