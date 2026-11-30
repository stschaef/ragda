#!/usr/bin/env bash
# gen-natcases.sh: write scripts/nat-prim-oracle/cases/*.agda, one file per row.
D="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/cases"
mkdir -p $D
rm -f $D/*.agda
row() { # name, then one body per line
  local n=$1; shift
  {
    echo "module $n where"
    echo "open import Agda.Builtin.Nat"
    echo "open import Agda.Builtin.Bool"
    echo "open import Agda.Builtin.Equality"
    echo
    local i=0
    for b in "$@"; do
      i=$((i+1))
      echo "r$i : $b"
      echo "r$i = refl"
    done
  } > $D/$n.agda
}
two32=4294967296
two31=2147483648
m31=2147483647
two64=18446744073709551616
m64=18446744073709551615
# _+_
row AccPlus "10000 + 1 ≡ 10001" "0 + 0 ≡ 0" "$m31 + 1 ≡ $two31" "$m64 + 1 ≡ $two64" "$two64 + $two64 ≡ 36893488147419103232"
row RejPlusZero "0 + 0 ≡ 1"
row RejPlus31 "$m31 + 1 ≡ $m31"
row RejPlus64 "$m64 + 1 ≡ 0"
# _-_
row AccMinus "5 - 7 ≡ 0" "7 - 5 ≡ 2" "0 - 0 ≡ 0" "0 - 3 ≡ 0" "$two31 - 1 ≡ $m31" "$two64 - 1 ≡ $m64" "5 - $two64 ≡ 0"
row RejMinusUnderflow "5 - 7 ≡ 1"
row RejMinusWrap64 "0 - 1 ≡ $m64"
row RejMinus31 "$two31 - 1 ≡ $two31"
# _*_
row AccTimes "0 * 5 ≡ 0" "6 * 7 ≡ 42" "65536 * 32768 ≡ $two31" "$two32 * $two32 ≡ $two64"
row RejTimes31 "65536 * 32768 ≡ 0"
row RejTimes64 "$two32 * $two32 ≡ 0"
row RejTimesZero "0 * 5 ≡ 5"
# div-helper k m n j = k + (n + m - j) / (m + 1)   (n + m >= j)
row AccDiv "div-helper 0 4 17 4 ≡ 3" "div-helper 0 0 9 0 ≡ 9" "div-helper 7 4 2 3 ≡ 7" "div-helper 0 1 $two64 1 ≡ 9223372036854775808" "div-helper 0 0 0 0 ≡ 0"
row RejDiv "div-helper 0 4 17 4 ≡ 4"
row RejDivBySucZero "div-helper 0 0 9 0 ≡ 0"
row RejDiv64 "div-helper 0 1 $two64 1 ≡ 0"
# mod-helper k m n j
row AccMod "mod-helper 0 4 17 4 ≡ 2" "mod-helper 1 4 2 3 ≡ 3" "mod-helper 0 0 9 0 ≡ 0" "mod-helper 0 $two31 18446744073709551617 $two31 ≡ 5"
row RejMod "mod-helper 0 4 17 4 ≡ 3"
row RejModOtherwise "mod-helper 1 4 2 3 ≡ 0"
row RejMod64 "mod-helper 0 $two31 18446744073709551617 $two31 ≡ 0"
# _==_
row AccEq "($two31 == $two31) ≡ true" "($m31 == $two31) ≡ false" "(0 == 0) ≡ true" "($two64 == $two64) ≡ true" "($two64 == 0) ≡ false"
row RejEq31 "($m31 == $two31) ≡ true"
row RejEq64 "($two64 == 0) ≡ true"
row RejEqZero "(0 == 0) ≡ false"
# _<_
row AccLess "($m31 < $two31) ≡ true" "(5 < 5) ≡ false" "(0 < 0) ≡ false" "(0 < 1) ≡ true" "($m64 < $two64) ≡ true" "($two64 < $m64) ≡ false"
row RejLessRefl "(5 < 5) ≡ true"
row RejLess64 "($two64 < $m64) ≡ true"
row RejLessZero "(0 < 0) ≡ true"
# Non-literal arguments: NoReduction, then the clauses.
row AccClauses "{n : Nat} → 0 + n ≡ n" "{n : Nat} → 3 + n ≡ suc (suc (suc n))" "{n : Nat} → suc n + 2 ≡ suc (n + 2)" "{n : Nat} → (zero == suc n) ≡ false"
row RejClausesNeutral "{n : Nat} → n + 0 ≡ n"
row RejClausesMinus "{n : Nat} → n - 0 ≡ 0"
ls $D | wc -l
