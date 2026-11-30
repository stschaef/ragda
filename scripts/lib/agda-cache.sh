# Source this to answer repeated reference-`agda` runs from the shared cache:
#
#   . scripts/lib/agda-cache.sh
#
# It puts scripts/agda-cache/ (whose `agda` is a caching shim, see the comment
# at its top) ahead of the real agda on PATH, so `agda ...` and
# `systemd-run ... agda ...` in any oracle go through the cache unchanged.
# AGDA_CACHE=0 in the environment turns the shim into a plain pass-through.
_agda_cache_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")/../agda-cache" && pwd)"
case ":$PATH:" in
  *":$_agda_cache_dir:"*) ;;
  *) export PATH="$_agda_cache_dir:$PATH" ;;
esac
unset _agda_cache_dir
