"""Reopen saved shard/message pairs in new processes, compare committed hashes."""

import json
import os
import sys
from pathlib import Path

from native import keys, l

if __name__ == "__main__":
    version, engine, label = sys.argv[2:]
    rows = [json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines()]
    [(v, name, event, context, receipt)] = [
        row for row in rows if row[:3] == [int(version), engine, label]
    ]
    client = (
        l.Emulator(os.environ["TRANSFER_EMULATOR"], os.environ["TRANSFER_CLI"])
        if engine == "cpp"
        else l.Executor(os.environ["TRANSFER_EXECUTOR"])
    )
    assert client.name == name
    result = client.run(context)
    assert result["outcome"] == "accepted"
    assert all(receipt[k] == result[k] for k in keys)
