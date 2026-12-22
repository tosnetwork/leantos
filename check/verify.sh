#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )) || [[ $# == 1 && "$1" != --main ]]; then
    echo "usage: $0 [--main]" >&2; exit 2
fi
check/toolchain.sh
check/antt.sh
bazel build --define checked=off --profile=bazel-quorum-profile.gz //quorum //driver
test -s bazel-bin/quorum/quorum.theorem
test -s bazel-bin/driver/driver.verdict
cmp bazel-bin/driver/driver.verdict bazel-bin/driver/driver
sha256sum bazel-bin/quorum/quorum.theorem bazel-bin/driver/driver
check/negative.sh
python3 check/compare.py "$@"
