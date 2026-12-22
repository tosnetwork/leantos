#!/usr/bin/env bash
# Use a clean, sibling checkout of the project-maintained Rattle toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."
pin=3237c1496bb7566637d2bacf51c67d8c984d4e56
case "$(git -C ../rattle remote get-url origin)" in
    https://github.com/tosnetwork/rattle.git|https://github.com/tosnetwork/rattle|git@github.com:tosnetwork/rattle.git) ;;
    *) echo "Expected tosnetwork/rattle" >&2; exit 1 ;;
esac
[[ "$(git -C ../rattle rev-parse HEAD)" = "$pin" ]] || {
    echo "Expected Rattle $pin" >&2; exit 1;
}
git -C ../rattle diff --quiet HEAD -- || { echo "Modified Rattle checkout" >&2; exit 1; }
if [[ ! -x ../rattle/rattle/build/rattle ]]; then
    echo "Build the pinned Rattle compiler first (see README.md)" >&2
    exit 1
fi
sha256sum ../rattle/rattle/build/{rattle,cargo/release/antt}
