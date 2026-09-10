#!/usr/bin/env bash
# Standard invocations of the conformance harness.
#
#   scripts/conformance.sh                  # our binary, agda suites, JSON + baseline diff
#   scripts/conformance.sh mikan            # our binary, mikan suites
#   scripts/conformance.sh reference        # upstream Haskell agda, to validate the harness
#   scripts/conformance.sh compare          # ours vs reference, markdown report
#   scripts/conformance.sh selftest         # check the RSS/timeout machinery on this host
#   scripts/conformance.sh list             # case counts per suite, both repos
#
# Results land in target/conformance/. The most recent run of each kind is kept
# as the baseline for the next one, so a plain `scripts/conformance.sh` tells you
# what changed since you last ran it.
#
# Environment:
#   AGDA_REFERENCE_REPO   default ~/agda
#   MIKAN_REFERENCE_REPO  default ~/mikan
#   AGDA_BIN              reference Haskell binary for `reference`/`compare`
#                         (default: whatever `agda` resolves to on $PATH)
#   JOBS                  default: number of cores
#   TIMEOUT               per-case seconds, default 60
#   MAX_RSS               per-case ceiling, e.g. 4G (default: unset)

set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$here"

out="$here/target/conformance"
mkdir -p "$out"

jobs="${JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)}"
timeout="${TIMEOUT:-60}"
agda_bin="${AGDA_BIN:-$(command -v agda || true)}"

extra=()
if [[ -n "${MAX_RSS:-}" ]]; then extra+=(--max-rss "$MAX_RSS"); fi

cargo build --quiet -p conformance
harness="$here/target/debug/conformance"

roll() { # keep the previous run as the baseline
  local f="$1"
  [[ -f "$f" ]] && mv "$f" "${f%.json}.baseline.json"
  return 0
}

case "${1:-agda}" in
  agda|mikan)
    repo="${1:-agda}"
    json="$out/$repo.json"
    baseline="$out/$repo.baseline.json"
    roll "$json"
    args=(run --repo "$repo" --jobs "$jobs" --timeout "$timeout" --json "$json" "${extra[@]}")
    [[ -f "$baseline" ]] && args+=(--baseline "$baseline")
    exec "$harness" "${args[@]}"
    ;;

  reference)
    # Validates the harness itself: upstream Agda should pass essentially all of
    # its own suite. Anything that does not is either version drift between the
    # binary and the checkout, or a bug in our reproduction of the test
    # semantics -- and the second kind is the one that matters.
    [[ -n "$agda_bin" ]] || { echo "no agda binary; set AGDA_BIN" >&2; exit 2; }
    repo="${2:-agda}"
    json="$out/$repo-reference.json"
    roll "$json"
    # `--fdebug` because a released Agda is normally built with -fdebug; drop it
    # if `agda --version` does not list the debug flag.
    exec "$harness" run --repo "$repo" --reference "$agda_bin" --fdebug \
        --jobs "$jobs" --timeout "$timeout" --json "$json" "${extra[@]}"
    ;;

  compare)
    repo="${2:-agda}"
    "$harness" compare \
        --ours "$out/$repo.json" \
        --reference "$out/$repo-reference.json" \
        --top "${TOP:-15}" \
        --out "$out/$repo-comparison.md"
    cat "$out/$repo-comparison.md"
    ;;

  selftest)
    exec "$harness" selftest
    ;;

  list)
    "$harness" list --repo agda --suite all
    echo
    "$harness" list --repo mikan --suite all
    ;;

  *)
    echo "usage: $0 [agda|mikan|reference|compare|selftest|list]" >&2
    exit 2
    ;;
esac
