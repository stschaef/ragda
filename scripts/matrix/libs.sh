# libs.sh: the seven libraries of the six-way matrix.  Sourced by matrix.sh.
# lib_roots <lib>: the library's pristine source dirs, own library first, then
# the dependencies (same layout as scripts/codebase-compare/run.sh, which
# chain-t324.sh drives).  lib_edit <lib>: a perl s/// applied to every copied
# .agda-lib, the same for all three checkers.
RAGDA_WORK=${RAGDA_WORK:-$HOME/ragda-work}
S=${SRC_ROOT:-$RAGDA_WORK}
ALL_LIBS="TypeTopology 1lab stdlib cubical ccl grammars categories"
# MIKAN_VARIANT=1: the Mikan-patched copies (git repos under $V, one per library)
# replace the pristine sources, so any checker can be run on the variant Mikan
# was given (rows are labelled <checker>@mikan-variant by report.pl).
V=${VARIANT_ROOT:-$RAGDA_WORK/matrix-mikan-src}
# The Mikan maintainers' own ports (and Mikan-compatible branches of the user's libraries),
# read-only clones under $PORTS (see $PORTS/SOURCES.txt for the commits).  Same sources for
# all three checkers, whatever MIKAN_VARIANT says.  ccl/grammars ports sit on the Mikan cubical port.
PORTS=${PORTS_ROOT:-$RAGDA_WORK/mikan-ports}
PORT_LIBS="stdlib-mikanport cubical-mikanport categories-mikanport ccl-mikanport grammars-mikanport"
lib_roots() {
  case $1 in
    stdlib-mikanport)     echo "$PORTS/agda-stdlib"; return ;;
    cubical-mikanport)    echo "$PORTS/agda-cubical"; return ;;
    categories-mikanport) echo "$PORTS/agda-categories $PORTS/agda-stdlib"; return ;;
    ccl-mikanport)        echo "$PORTS/ccl-mikan-2026 $PORTS/agda-cubical"; return ;;
    grammars-mikanport)   echo "$PORTS/gsa-mikan-2026/src $PORTS/ccl-mikan-2026 $PORTS/agda-cubical"; return ;;
  esac
  if [ "${MIKAN_VARIANT:-0}" = 1 ]; then
    case $1 in
      TypeTopology) echo "$V/TypeTopology" ;;
      1lab)         echo "$V/1lab" ;;
      stdlib)       echo "$V/stdlib" ;;
      cubical)      echo "$V/cubical" ;;
      ccl)          echo "$V/ccl $V/cubical" ;;
      grammars)     echo "$V/grammars $V/ccl $V/cubical" ;;
      categories)   echo "$V/categories $V/stdlib" ;;
      *) echo "libs.sh: unknown library $1" >&2; return 1 ;;
    esac
    return
  fi
  case $1 in
    TypeTopology) echo "$S/libs/TypeTopology" ;;
    1lab)         echo "$S/libs/1lab-pre-mikan" ;;
    stdlib)       echo "$S/dl/stdlib-317edd8d" ;;
    cubical)      echo "$S/cubical-clone" ;;
    ccl)          echo "$S/cubical-categorical-logic-clone $S/cubical-clone" ;;
    grammars)     echo "$S/libs/grammars $S/cubical-categorical-logic-clone $S/cubical-clone" ;;
    categories)   echo "$S/libs/agda-categories $S/dl/stdlib-317edd8d" ;;
    *) echo "libs.sh: unknown library $1" >&2; return 1 ;;
  esac
}
lib_edit() {
  [ "${MIKAN_VARIANT:-0}" = 1 ] && { echo ""; return; }   # the variant repos carry their own .agda-lib edits
  case $1 in
    categories) echo 's/standard-library-2\.4/standard-library/' ;;
    *) echo "" ;;
  esac
}
