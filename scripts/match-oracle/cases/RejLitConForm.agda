module RejLitConForm where
-- A literal argument tries the literal branch, then its constructor form,
-- then the catch-all (`litFrame l $ cFrame $ catchallFrame stack`,
-- CompiledClause/Match.hs).  The constructor form was skipped once a literal
-- branch existed, so `g 1 true` fell to the catch-all (true) instead of the
-- earlier `suc n` clause (false): this row was a WRONG ACCEPT.
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

g : Nat → Bool → Bool
g 1 false = true
g (suc n) b = false
g n b = true

t : g 1 true ≡ true
t = refl
