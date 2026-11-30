-- Not a float row, but found by this port: once Agda.Builtin.Float loaded,
-- Fail/NegativeIntegerLiteral (which imports it through Common.Prelude) was
-- accepted.  A negative literal is fromNeg, or NoBindingForBuiltin with
-- FROMNEG unbound (ConcreteToAbstract.hs:881); it is never a raw LitNat.
module RejNegativeNatLiteral where
open import Agda.Builtin.Nat

n : Nat
n = -1
