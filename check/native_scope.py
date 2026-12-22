"""Additional reviewed source revisions that reuse the frozen replay engines."""

# Settlement is only called in tests and proof harnesses at this revision.
# The CMake addition is a standalone test. See CI.md for the review boundary.
SETTLEMENT = "73a5562b33e28f5251b13fcdd25ba332fc3c85ff"
RUST_BASE = "44ef248666a7de7a61e2ea2ca6c1f11cdd6ebcfc"


def reviewed(tos, rtos):
    return (tos, rtos) == (SETTLEMENT, RUST_BASE)
