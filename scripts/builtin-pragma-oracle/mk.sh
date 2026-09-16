#!/usr/bin/env bash
# Write the oracle bodies.  Run once; kept beside them so the fixtures can be
# regenerated verbatim rather than hand-edited into disagreement.
set -eu
d="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/bodies"
mkdir -p "$d"

# ---- BUILTIN CHAR: the wrong-type pin -------------------------------------
cat > "$d/AccChar.body" <<'EOF'
-- `(builtinChar |-> builtinPostulate tset)`: a postulate of type `Set`.
postulate Char : Set

{-# BUILTIN CHAR Char #-}
EOF

cat > "$d/RejCharWrongType.body" <<'EOF'
-- The soundness pin.  Identical to `AccChar` except that the postulate has
-- the wrong type, so `bindBuiltinInfo`'s `checkExpr e tset` must reject it.
-- A table entry added without its type check would accept this and the
-- checker would then believe `Set → Set` is the type of character literals.
postulate Char : Set → Set

{-# BUILTIN CHAR Char #-}
EOF

cat > "$d/RejCharNotPostulate.body" <<'EOF'
-- `BuiltinMustBePostulate`: the type is right, the *definition* is not a
-- postulate.  `bindBuiltinInfo`'s `Axiom{} <- theDef` guard.
data Char : Set where
  mkChar : Char

{-# BUILTIN CHAR Char #-}
EOF

cat > "$d/RejCharTwice.body" <<'EOF'
-- `DuplicateBuiltinBinding`.  A table entry whose `bindBuiltinName` skipped
-- the duplicate check would silently rebind CHAR to the second postulate.
postulate Char  : Set
postulate Char' : Set

{-# BUILTIN CHAR Char  #-}
{-# BUILTIN CHAR Char' #-}
EOF

# ---- what binding CHAR actually *means* -----------------------------------
cat > "$d/AccCharLiteral.body" <<'EOF'
-- What the binding buys, and therefore what a wrong binding would corrupt:
-- a character literal is typed at whatever CHAR names.
postulate Char : Set

{-# BUILTIN CHAR Char #-}

c : Char
c = 'a'
EOF

cat > "$d/RejCharLiteralWrongType.body" <<'EOF'
-- The swapped sibling of `AccCharLiteral`: the literal must *not* check
-- against the other base type in the prelude.  If it did, binding CHAR would
-- be telling the checker something false about every literal in the file.
postulate Char : Set

{-# BUILTIN CHAR Char #-}

c : Nat
c = 'a'
EOF

cat > "$d/RejCharLiteralNoBuiltin.body" <<'EOF'
-- The same file with the pragma removed: `NoBindingForBuiltin CHAR`.  This
-- is what makes `AccCharLiteral` evidence rather than a coincidence --
-- without the pragma the literal has no type at all.
postulate Char : Set

c : Char
c = 'a'
EOF

# ---- BUILTIN STRING -------------------------------------------------------
cat > "$d/AccString.body" <<'EOF'
-- `(builtinString |-> builtinPostulate tset)`.
postulate String : Set

{-# BUILTIN STRING String #-}
EOF

cat > "$d/RejStringWrongType.body" <<'EOF'
-- `AccString` with the wrong type; see `RejCharWrongType`.
postulate String : Set → Set

{-# BUILTIN STRING String #-}
EOF

# ---- BUILTIN IO: the one of the seven whose type is not `tset` ------------
cat > "$d/AccIO.body" <<'EOF'
-- `(builtinIO |-> builtinPostulate (tset --> tset))`: the arity is the whole
-- difference between this row and the other six.
postulate IO : Set → Set

{-# BUILTIN IO IO #-}
EOF

cat > "$d/RejIOWrongType.body" <<'EOF'
-- The arity pin: `IO` at `Set` rather than `Set → Set`.  A row copied from
-- CHAR's without changing the type builder would accept this.
postulate IO : Set

{-# BUILTIN IO IO #-}
EOF

# ---- BUILTIN MAYBE: a data type whose constructors the pragma binds --------
cat > "$d/AccMaybe.body" <<'EOF'
-- `(builtinMaybe |-> BuiltinData (tset --> tset) [builtinNothing, builtinJust])`.
-- The pragma binds NOTHING and JUST too, by arity, so this one row is three
-- bindings and each constructor is checked against its own transcribed type.
data Maybe (A : Set) : Set where
  just    : A → Maybe A
  nothing : Maybe A

{-# BUILTIN MAYBE Maybe #-}
EOF

cat > "$d/RejMaybeWrongArity.body" <<'EOF'
-- `inductiveCheck`: MAYBE must have exactly two constructors.  A third one
-- means `bindBuiltinData` has no builtin to pair it with, and binding NOTHING
-- or JUST to the wrong constructor would make every `maybe`-shaped reflection
-- primitive read the wrong field.
data Maybe (A : Set) : Set where
  just    : A → Maybe A
  nothing : Maybe A
  other   : Maybe A

{-# BUILTIN MAYBE Maybe #-}
EOF

cat > "$d/RejMaybeWrongType.body" <<'EOF'
-- MAYBE at `Set` rather than `Set → Set`: the arity pin, as `RejIOWrongType`
-- is for the postulate rows.
data Maybe : Set where
  just    : Nat → Maybe
  nothing : Maybe

{-# BUILTIN MAYBE Maybe #-}
EOF

# ---- BUILTIN that is still refused ----------------------------------------
cat > "$d/RejUnportedBuiltin.body" <<'EOF'
-- SIGMA has no `coreBuiltins` entry ported.  It must stay refused: the point
-- of the table being partial is that an unported builtin is an honest exit
-- 86, not a silent accept.  `agda` rejects this too -- the record is not the
-- one SIGMA's type describes -- so the row is `Rej` for both binaries.
record Sigma (A : Set) : Set where
  field fst : A

{-# BUILTIN SIGMA Sigma #-}
EOF

cat > "$d/RejNoSuchBuiltin.body" <<'EOF'
-- `NoSuchBuiltinName`: a pragma naming a builtin that does not exist at all.
postulate X : Set

{-# BUILTIN THERE_IS_NO_SUCH_BUILTIN X #-}
EOF

# ---- COMPILE / FOREIGN ----------------------------------------------------
cat > "$d/AccCompileUnknownBackend.body" <<'EOF'
-- Measured against `agda` 2.9.0 typechecking with no backend loaded: an
-- unrecognised backend name in a COMPILE pragma is neither an error nor a
-- warning.  `addPragma` does no validation at all; the only reader is
-- `getUniqueCompilerPragma`, which only a backend calls.
{-# COMPILE ThereIsNoSuchBackend Bool = utter nonsense #-}
EOF

cat > "$d/AccCompileJS.body" <<'EOF'
-- The pragma that stood between `Agda/Builtin/Bool.agda` and exit 0, copied
-- from it.  `--js` is not a recognised option in this build and `agda` here
-- is not running a backend either, so both are typechecking only.
{-# COMPILE JS Bool = function (x,v) { return ((x)? v["true"]() : v["false"]()); } #-}
EOF

cat > "$d/AccCompileGHC.body" <<'EOF'
-- The GHC spelling, from `Agda/Builtin/Unit.agda`'s shape.
{-# COMPILE GHC Bool = data Bool (False | True) #-}
EOF

cat > "$d/AccForeignUnknownBackend.body" <<'EOF'
-- `addForeignCode` has no name to resolve and no check whatsoever; an
-- unrecognised backend is accepted in silence by `agda` too.
{-# FOREIGN ThereIsNoSuchBackend any code at all #-}
EOF

cat > "$d/AccForeignGHC.body" <<'EOF'
{-# FOREIGN GHC import qualified Data.Text #-}
EOF

cat > "$d/AccCompileConstructor.body" <<'EOF'
-- `unambiguousConOrDef` accepts an unambiguous *constructor*, not only a
-- `Def`.  A port that only handled `A.Def` would drop this pragma.
{-# COMPILE ThereIsNoSuchBackend true = whatever #-}
EOF

# ---- the four wrong accepts opening the COMPILE arm exposed ---------------
#
# None of these is about a pragma.  They are here because the `COMPILE`
# refusal was the only thing keeping the `test/Fail` cases that name them at
# exit 86, so they are what this suite has to keep shut now that it is open.
cat > "$d/RejAsPatternShadowsConstructor.body" <<'EOF'
-- `~/agda/test/Fail/Issue4631AsPatternShadowsConstructor`.  An `@`-variable
-- may not shadow a constructor (#4631): upstream warns
-- `AsPatternShadowsConstructorOrPatternSynonym`, *ignores the binding*, and
-- the `true` on the right is then the constructor, so the clause is
-- `[UnequalTypes] Bool is not a subtype of Set`.  Binding it makes the file
-- check, which is what this build did.
test : Set → Set
test true@_ = true
EOF

cat > "$d/AccAsPatternFreshName.body" <<'EOF'
-- The sibling that must keep working: an `@`-variable that shadows nothing is
-- an ordinary binding, and the `A` on the right is it.
test : Set → Set
test A@_ = A
EOF

cat > "$d/RejAbsurdMatchArgsAreCompared.body" <<'EOF'
-- `~/agda/test/Fail/Issue2580`, whose golden is `[UnequalTerms]`.  Two bugs
-- met here: `bothAbsurd` without its `isAbsurdLambdaName` guard treated every
-- user-written absurd match as an absurd lambda and returned "equal" without
-- looking at the spines; and positivity saw no match in an absurd clause, so
-- the argument was `Unused`, hence `Nonvariant`, hence skipped.  Either one
-- alone is enough to accept this file.
data Empty : Set where

data _==_ {A : Set} (x : A) : A → Set where
  refl : x == x

abort : (A : Set) {_ : Empty} → A
abort A {}

test : (x y : Empty) → abort Bool {x} == abort Bool {y}
test x y = refl
EOF

cat > "$d/AccAbsurdMatchSameArg.body" <<'EOF'
-- The Acc sibling of `RejAbsurdMatchArgsAreCompared`, differing only in that
-- both sides really are the same argument.  Without it the Rej row could be
-- passed by refusing absurd matches outright.
data Empty : Set where

data _==_ {A : Set} (x : A) : A → Set where
  refl : x == x

abort : (A : Set) {_ : Empty} → A
abort A {}

test : (x : Empty) → abort Bool {x} == abort Bool {x}
test x = refl
EOF

cat > "$d/RejLiteralTooBig.body" <<'EOF'
-- `~/agda/test/Fail/LiteralTooBig`.  `expandLitPattern` refuses a natural
-- literal pattern above 20 (and below 0); this port splits on the literal
-- rather than expanding it, so the guard had nowhere to fire.
test : Nat → Set
test 42 = Nat
test _  = Nat
EOF

cat > "$d/AccLiteralSmallEnough.body" <<'EOF'
-- The sibling: 20 is the boundary `expandLitPattern` allows.
test : Nat → Set
test 20 = Nat
test _  = Nat
EOF

cat > "$d/AccCompileNotInScope.body" <<'EOF'
-- A COMPILE pragma naming nothing.  Upstream `notInScopeWarning`s and drops
-- it; the warning is benign, so the file still exits 0.  Measured against
-- `agda` 2.9.0, which prints `warning: -W[no]NotInScope` and exits 0.
{-# COMPILE ThereIsNoSuchBackend thereIsNoSuchName = whatever #-}
EOF
