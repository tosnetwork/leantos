#!/usr/bin/env bash
# Both fixtures have only loopback bindings and no archive peers.
set -euo pipefail
[[ $# == 5 && "$1" == --configs && "$2" == "$PWD" && "$PWD" == "$TMPDIR"/.tmp* ]]
[[ "$3" == --zerostate && "$4" == "$PWD/zero" && "$5" == --initial-sync-disabled ]]
if [[ ! -e config.json ]]; then
    python3 - <<'INIT'
import json
import os
from pathlib import Path

path = Path("default_config.json")
cfg = json.loads(path.read_text())
for key in ("ip_address", "ip_address_quic"):
    host, port = cfg[key].split(":")
    if host != "127.0.0.1" or not 0 <= int(port) <= 65535:
        raise ValueError("unexpected fixture binding")
name = "authenticated-global.json" if os.environ.get("RECOVERY_HISTORY") == "1" else "global.json"
if cfg["ton_global_config_name"] != name:
    raise ValueError("unexpected global configuration")
peers = json.loads(Path(name).read_text())
if peers["dht"]["static_nodes"]["nodes"] != [] or peers["liteservers"] != []:
    raise ValueError("fixture must not have bootstrap peers")
cfg["sync_by_archives"] = False
path.write_text(json.dumps(cfg))
INIT
    # The nonzero fixture separately calls the node for config generation.
    if [[ ${RECOVERY_HISTORY:-0} == 0 ]]; then
        [[ ! -e config-init.log ]]
        "$RECOVERY_NODE" "$@" --process-conf-and-exit >config-init.log 2>&1
        [[ -s config.json ]]
        grep -Fq 'created config file' config-init.log
        if grep -Fq 'Node services started.' config-init.log; then exit 1; fi
    fi
fi
exec "$RECOVERY_NODE" "$@"
