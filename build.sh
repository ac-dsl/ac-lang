#!/bin/sh
# Build (or `./build.sh test`) and show only diagnostics. Fails if any file switches the heartbeat
# limit off: a proof that needs that is a performance bug, not a proof.
cd "$(dirname "$0")" || exit 1
if grep -rnE "set_option +maxHeartbeats +0" --include='*.lean' ACLang ACLangTest; then
  echo "build.sh: \`maxHeartbeats 0\` is not allowed"; exit 1
fi
if [ "$1" = test ]; then shift; set -- test "$@"; else set -- build "$@"; fi
timeout 1800 lake "$@" 2>&1 | grep -v "^✔\|^⣿\|^trace:\|Building\|^info: \[\|^ *\[apply\]\|^Hint\|^Note: This linter\|^$" | head -${LINES_MAX:-80}
