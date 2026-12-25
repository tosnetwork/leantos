#!/usr/bin/env bash
# Check the very same spec module with the standalone AnTT executable.
set -euo pipefail
cd "$(dirname "$0")/.."
rattle=$(realpath ../rattle)
project=$(mktemp -d)
trap 'rm -rf "$project"' EXIT
mkdir "$project/src"
name=${1:-quorum}
case "$name" in quorum|validator|fees|transfer|pool|certificates|finality|blocks|handover|restart|elector|tvm|relay|cells|recovery) ;; *) exit 2 ;; esac
cp "$name"/specs/Lib.antt "$project/src/"
cd "$project"
python3 - "$rattle/antt/lib" "$name" > antt-project.json <<'PY'
import json
import sys
lib = sys.argv[1]
print(json.dumps({"name": sys.argv[2], "mounts": {"std": lib, "native": lib + "/native"},
                  "native-extensions": ["nat"]}))
PY
"$rattle/rattle/build/cargo/release/antt" check --no-cache src
