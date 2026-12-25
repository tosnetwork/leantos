"""Reconstruct the candidate summaries from a local, pinned RTOS Git object."""

import base64
import json
import subprocess
from hashlib import sha256

from frames import controls, inspect, require

REV = "cc1e5ef143ec13efb0d78a9541ba212706c79449"
CI_REV = "aff10f52f35306bf772e2b2f951c2d7116a9a74d"
FAMILIES = (
    "mixed-v17-cross-validation",
    "native-v17-nonempty-candidates",
    "native-shard-transitions",
    "native-first-merge-rtos-collated",
)
STAGES = ("ok", "candidate_id_mismatch", "prev_state_mismatch", "new_state_mismatch")


def digest(data):
    return sha256(data).hexdigest()


def stage(bits):
    return next((min(i + 1, 3) for i, x in enumerate(bits) if not x), 0)


def extract(repo, revision):
    require(revision in (REV, CI_REV), "fixture revision")

    def fixture(file):
        path = "rtos/tests/data/conformance/validate/fixtures/" + file
        return subprocess.check_output(
            ["git", "-C", repo, "show", revision + ":" + path], timeout=45
        )

    total = merged = selected = supplied = absent = 0
    for family in FAMILIES:
        blobs = (
            {}
            if family == "native-shard-transitions"
            else json.loads(fixture(family + ".blobs.json"))
        )

        def raw(x, lookup=blobs):
            return base64.b64decode(
                lookup[x["blob"]] if isinstance(x, dict) else x, validate=True
            )

        for line in fixture(family + ".jsonl").splitlines():
            total += 1
            row = json.loads(line)
            effect = row["effects"]
            reason = effect.get("reason", "ok")
            if reason not in STAGES:
                continue
            ctx = row["context"]
            fake = int(ctx.get("skip_shard_signatures", False))
            states = [
                raw(s["state"])
                for prev in ctx["prev"]
                for s in ctx["states"]
                if s["block"] == prev
            ]
            require(
                len(states) == len(ctx["prev"]) or (not states and reason == STAGES[1]),
                "prior inventory",
            )
            supplied += len(states)
            absent += not states
            name = row["metadata"]["fixture_id"]
            block = raw(ctx["block"])
            flags, cuts, order, key, same, virtual, pruned = inspect(block, ctx, states)
            require(reason == STAGES[stage(flags)], "phase")
            require(
                effect["outcome"] == ("accepted" if not stage(flags) else "rejected"),
                "effect",
            )
            if selected == 0:
                controls(block)
            selected += 1
            if len(states) == 2:
                merged += 1
                reverse = inspect(block, ctx, states[::-1])
                require(stage(reverse[0]) == 2, "reversed parents")
            yield (
                family,
                name,
                fake,
                len(ctx["prev"]),
                *(int(x) for x in flags),
                int(same),
                cuts,
                len(order),
                virtual,
                pruned,
                digest(b"".join(order[:1])),
                digest(b"".join(order)),
                key,
            )
    require(
        (total, selected, merged, supplied, absent) == (245, 73, 5, 72, 6),
        "fixture inventory",
    )


def encode(data):
    return "".join(" ".join(map(str, row)) + "\n" for row in data).encode()
