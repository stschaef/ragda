-- Agda issue #2897: a NAMED where-module in a context the clause refined.
-- This is the ⊥-proving shape, and it is the reason
-- `ensureNoNamedWhereInRefinedContext` exists at all.
--
-- `M'` is named, so it can be `open`ed from outside the clause -- `bad` does
-- exactly that.  Inside the clause the pattern has refined the module
-- parameter `n` to `suc n₁`, so `T n` is `⊥` and `t : ⊥`; outside it, `M'` is
-- taken to have `M`'s own telescope, where `n` is still a variable.  So
-- `M.bad zero` hands back a `⊥` that was only ever built under `n = suc _`.
-- `loop` is that ⊥.
--
-- Real `agda` 2.9.0 rejects this at line 20 with
--
--     error: [NamedWhereModuleInRefinedContext]
--     ... the module parameters have been refined to
--       n = suc n
--     when checking the named where block M'
--
-- (measured, not guessed).
--
-- # This row does not yet discriminate, and here is why
--
-- `ragda` rejects it, but at exit 86 and for an UNRELATED reason: this build's
-- `rules::lhs` refuses to refine a module parameter at all, with "index
-- unification needs Deletion (the K rule)", and that refusal happens before
-- `check_where` runs.  So the guard in `rules::decl`
-- (`ensure_no_named_where_in_refined_context`) is never reached from Agda
-- source, and this file currently passes for free.
--
-- `AccWhereRefinedParam` is the pin for that: it is the same refinement with
-- the exploit taken out, `agda` accepts it, and `ragda` over-rejects.  When
-- that row turns PASS, this row becomes load-bearing -- and if it turns
-- WRONG-ACCEPT at the same moment, the guard is broken.  Until then the guard
-- is held only by `rules::decl`'s `is_weakening_matches_upstreams_equations`.
module RejWhereRefined where

data ⊥ : Set where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

T : Nat → Set
T zero    = Nat
T (suc n) = ⊥

data Fin : Nat → Set where
  fz : {n : Nat} → Fin (suc n)

module M (n : Nat) where

  foo : Fin n → T n → Nat
  foo fz t = zero
    module M' where
      bar : ⊥
      bar = t

  bad : ⊥
  bad = M'.bar

loop : ⊥
loop = M.bad zero
