#!/bin/sh
# Build, `./build.sh test` (and check that doc/lang.md is current), or `./build.sh doc` (regenerate
# it), showing only diagnostics; exits non-zero if lake or the doc check fails. Fails if any file
# switches the heartbeat limit off: a proof that needs that is a performance bug, not a proof.
cd "$(dirname "$0")" || exit 1
if grep -rnE "set_option +maxHeartbeats +0" --include='*.lean' ACLang ACLangTest; then
  echo "build.sh: \`maxHeartbeats 0\` is not allowed"; exit 1
fi
L=../ac-core/scripts/literate.py; [ -f "$L" ] || L=.lake/packages/ACCore/scripts/literate.py
literate() { python3 "$L" --root . --src doc/lang.lit.md --out doc/lang.md --module ACLang "$@"; }
if [ "$1" = doc ]; then literate; exit; fi
pkgs=.lake/packages
grep -q '^packagesDir = "\.\./ac-core/\.lake/packages"' lakefile.toml && pkgs=../ac-core/.lake/packages
if [ ! -f "$pkgs/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
  lake exe cache get || echo "build.sh: warning: could not fetch Mathlib cache; building from source" >&2
fi
if [ "$1" = test ]; then shift; set -- test "$@"; else set -- build "$@"; fi
out=$(timeout 1800 lake "$@" 2>&1); status=$?
printf '%s\n' "$out" | grep -v "^✔\|^⣿\|^trace:\|Building\|^info: \[\|^ *\[apply\]\|^Hint\|^Note: This linter\|^$" | head -"${LINES_MAX:-80}"
[ $status -ne 0 ] && exit $status
if [ "$1" = test ]; then literate --check; fi
