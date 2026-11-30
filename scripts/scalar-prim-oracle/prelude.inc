-- Shared by every row of `scripts/scalar-prim-oracle.sh`.
--
-- Everything the `Agda.Builtin.*` modules would supply is declared here
-- instead, for two reasons.  The reference `agda` cannot be given
-- `-i src/data/lib/prim` (it collides with its own bundled copy and every case
-- dies on `AmbiguousTopLevelModuleName`), and `Agda.Builtin.Char` transitively
-- needs `Agda.Builtin.Nat`, which this port still refuses over `_+_`'s
-- termination.  A self-contained prelude makes each row a statement about the
-- primitive and nothing else.

data Bool : Set where
  false true : Bool
{-# BUILTIN BOOL  Bool  #-}
{-# BUILTIN FALSE false #-}
{-# BUILTIN TRUE  true  #-}

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat
{-# BUILTIN NATURAL Nat #-}

postulate Char : Set
{-# BUILTIN CHAR Char #-}

postulate String : Set
{-# BUILTIN STRING String #-}

postulate Word64 : Set
{-# BUILTIN WORD64 Word64 #-}

infixr 5 _::_
data List (A : Set) : Set where
  []   : List A
  _::_ : A -> List A -> List A
{-# BUILTIN LIST List #-}

infix 4 _==_
data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

-- The `T true = Unit; T false = Empty` discriminator.  A row written with
-- `==` already names the value it expected; `T` adds the other half -- it only
-- typechecks if the primitive actually *reduced* to a canonical `Bool`, so a
-- primitive that is declared and then silently goes stuck fails here and
-- passes nothing.
data Empty : Set where
record Unit : Set where
  constructor tt

T : Bool -> Set
T true  = Unit
T false = Empty

primitive
  primIsLower      : Char -> Bool
  primIsDigit      : Char -> Bool
  primIsAlpha      : Char -> Bool
  primIsSpace      : Char -> Bool
  primIsAscii      : Char -> Bool
  primIsLatin1     : Char -> Bool
  primIsPrint      : Char -> Bool
  primIsHexDigit   : Char -> Bool
  primToUpper      : Char -> Char
  primToLower      : Char -> Char
  primCharToNat    : Char -> Nat
  primNatToChar    : Nat -> Char
  primCharEquality : Char -> Char -> Bool

  primWord64ToNat   : Word64 -> Nat
  primWord64FromNat : Nat -> Word64

  primStringToList   : String -> List Char
  primStringAppend   : String -> String -> String
  primStringEquality : String -> String -> Bool
  primShowChar       : Char -> String
  primShowString     : String -> String
  primShowNat        : Nat -> String
