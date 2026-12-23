#!/usr/bin/env bash
# The frozen node exits after creating config.json. Perform that step
# once, before the test waits for services on the very first boot.
set -euo pipefail
[[ $# == 5 && "$1" == --configs && "$2" == "$PWD" && "$PWD" == "$TMPDIR"/.tmp* ]]
[[ "$3" == --zerostate && "$4" == "$PWD/zero" && "$5" == --initial-sync-disabled ]]
if [[ ! -e config.json ]]; then
    [[ ! -e config-init.log ]]
    # The synthetic genesis has no archive peers.
    python3 - <<'INIT'
import json
from pathlib import Path

path = Path("default_config.json")
cfg = json.loads(path.read_text())
if cfg["ip_address"] != "127.0.0.1:0" or cfg["ip_address_quic"] != "127.0.0.1:0":
    raise ValueError("unexpected fixture binding")
cfg["sync_by_archives"] = False
path.write_text(json.dumps(cfg))
INIT
    "$RECOVERY_NODE" "$@" --process-conf-and-exit >config-init.log 2>&1
    [[ -s config.json ]]
    grep -Fq 'created config file' config-init.log
    if grep -Fq 'Node services started.' config-init.log; then exit 1; fi
fi
exec "$RECOVERY_NODE" "$@"
