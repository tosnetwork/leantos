"""Reviewed names for the two executable command projections."""

COMMANDS = {
    "fee_replay.main": (
        "FeeCommand",
        "9bd5a484a175206fe110dedd681065bf9fe3430eb35d3eb12f8d19764474d1d5",
        "opaque labels and ASCII decimal u64 words in four fee formats",
        "receipt triples, retained prefix and stop status",
    ),
    "elector_replay.main": (
        "ElectionCommand",
        "52361526684834f31ec5eaf687027eaefa4d13f181596e60de846a596ae8d0c6",
        "first ten ASCII decimal u32 arguments and election bounds",
        "selection, two release attempts and eight output fields or refusal",
    ),
}

REPORTS = {
    "FeeCommand": (
        "ceilEq",
        "capEq",
        "bound",
        "join",
        "forwardEq",
        "gasEq",
        "rentEq",
        "exact",
        "checkedEq",
        "nextEq",
        "streamEq",
        "retained",
        "short",
        "reject",
        "decreases",
        "stable",
        "typedRow",
        "rejectToken",
    ),
    "ElectionCommand": (
        "order",
        "winner",
        "twice",
        "limits",
        "row",
        "short",
        "full",
        "safe",
        "words",
        "rejectToken",
        "suffix",
    ),
}


def check(module, proofs):
    expected = [module + "." + name for name in REPORTS[module]]
    if proofs != expected:
        raise ValueError(f"{module} proof reports differ from the reviewed names")
