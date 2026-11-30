module RejStaleMetaCaught where
open import ReflectCatchBase

open import ReflectCatchStale

-- StaleMeta is thrown in UnquoteM's ExceptT, which catchTC does not see
-- (Unquote.hs:684, "Don't catch Unquote errors!"): the handler must not run.
macro
  um : Meta → Term → TC ⊤
  um m hole = catchTC (unify hole (meta m [])) (unify hole (lit (nat 42)))

_ : um staleMeta ≡ 42
_ = refl
