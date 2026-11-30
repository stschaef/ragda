#!/usr/bin/env bash
# Workspace health check, grouped by file, so that during the parallel port we
# can see at a glance which module is broken and who owns it.
set -uo pipefail
cd "$(dirname "$0")/.."

echo "=== cargo check ==="
cargo check --workspace --all-targets --message-format=short 2>&1 \
  | grep -E '^(error|warning)' \
  | sed -E 's/^([a-z]+)(\[[A-Z0-9]+\])?: //' \
  | awk -F: '{print $1}' \
  | sort | uniq -c | sort -rn | head -30

echo
echo "=== errors by file ==="
cargo check --workspace --all-targets --message-format=short 2>&1 \
  | grep -E '^[^ ].*:[0-9]+:[0-9]+: error' \
  | awk -F: '{print $1}' | sort | uniq -c | sort -rn

echo
echo "=== totals ==="
errs=$(cargo check --workspace --all-targets --message-format=short 2>&1 | grep -c ': error')
echo "errors: $errs"
if [ "$errs" -eq 0 ]; then
  echo "=== tests ==="
  cargo test --workspace 2>&1 | grep -E '^test result:|running [0-9]+ tests' | tail -20
fi
