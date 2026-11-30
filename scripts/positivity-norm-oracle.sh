#!/usr/bin/env bash
# Positivity rows from the 2026-10-29 Succeed wrong-reject cluster
# (Bush, Issue1544, Polarity-pragma), differential against agda 2.9.0 with
# the error tag compared on Rej rows.  Same driver as irrelevance-oracle.sh.
#
# AccRecFieldNormalised: Succeed/Bush's record half.  Record field types are
# normalised before occurrence analysis (Positivity/OccurrenceAnalysis.hs:817,
# issue #1899), as constructor argument telescopes are.
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
KNOWN_AUDIT="${KNOWN_AUDIT:- }" exec "$here/irrelevance-oracle.sh" "$here/positivity-norm-oracle/cases"
