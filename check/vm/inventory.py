"""Render the exact CP0 intervals with the current body-proof status."""

from pathlib import Path

base = Path(__file__).parent
rows = [s.split() for s in (base / "ranges.tsv").read_text().splitlines()]
for i, (start, assigned, bits, version) in enumerate(rows):
    end = rows[i + 1][0] if i + 1 < len(rows) else "1000000"
    status = "open"
    if int(start, 16) >> 16 in (0, 1, 2, 18, 32, 33, 34, 48, 49, 50):
        status = "single-byte shuffle"
    byte = int(start, 16) >> 16
    if byte in (0x10, 0x11, *range(0x40, 0x60), 0x66, 0x6C):
        status = "compound stack projection"
    if 0x60 <= byte <= 0x6B and byte != 0x66:
        status = "dynamic stack up to 255 inputs"
    if byte in (0x6D, 0x6E, 0x6F):
        status = "null and tuple tags"
    if 0x70 <= byte <= 0x85:
        status = "integer literals"
    if 0x88 <= byte < 0xA0:
        status = "data pushes (ordinary leaves and bounded CALLX probes)"
    if 0xA0 <= byte <= 0xA8 or 0xB7A0 <= int(start, 16) >> 8 <= 0xB7A8:
        status = "signed arithmetic"
    if 0xB8 <= byte <= 0xC5 or 0xB7B8 <= int(start, 16) >> 8 <= 0xB7C3:
        status = "signed comparison and NaN"
    prefix = int(start, 16) >> 8
    if (
        0xB0 <= byte <= 0xB5
        or 0xB7B0 <= prefix <= 0xB7B5
        or 0xB600 <= prefix <= 0xB603
        or 0xB7B600 <= int(start, 16) <= 0xB7B603
    ):
        status = "bit logic and width"
    if 0xAA <= byte <= 0xAE or 0xB7AA <= prefix <= 0xB7AE:
        status = "shifts and powers"
    if 0xB608 <= prefix <= 0xB60B or 0xB7B608 <= int(start, 16) <= 0xB7B60B:
        status = "extrema and absolute value"
    if 0xC700 <= prefix <= 0xC705 or 0xC708 <= prefix <= 0xC713:
        status = "slice comparisons"
    if prefix in (
        0xD741,
        0xD742,
        0xD743,
        0xD745,
        0xD746,
        0xD747,
        0xD749,
        0xD74A,
        0xD74B,
    ):
        status = "slice capacity"
    if (
        0xD720 <= prefix <= 0xD724
        or 0xD730 <= prefix <= 0xD734
        or prefix in (0xD736, 0xD737)
    ):
        status = "slice windows"
    if prefix in (0xD726, 0xD727, 0xD728):
        status = "slice prefixes"
    if byte == 0xD4 or prefix in (0xD748, 0xD74C, 0xD760, 0xD761, 0xD762):
        status = "slice reads"
    if byte == 0xD6 or prefix in (0xD718, 0xD71C):
        status = "slice loads"
    if byte in (0xD2, 0xD3) or prefix in (0xD700, 0xD708, 0xD710, 0xD750):
        status = "integer loads"
    if 0xD764 <= prefix <= 0xD771:
        status = (
            "cell metadata" if prefix != 0xD766 else "cell metadata (CLEVEL native gap)"
        )
    if byte in (0xD0, 0xD1, 0xD5) or prefix in (0xD739, 0xD73A, 0xD73B):
        status = "cell loads" if prefix != 0xD73B else "cell loads (XLOADQ native gap)"
    if byte in (0xC8, 0xC9, 0xCE) or 0xCF30 <= prefix <= 0xCF3F or prefix == 0xCF50:
        status = "builder capacity"
    if byte in (0xCA, 0xCB) or 0xCF00 <= prefix <= 0xCF0F or 0xCF28 <= prefix <= 0xCF2B:
        status = "integer stores (priority and NaN native gaps)"
    if prefix in (0xCF40, 0xCF41, 0xCF42):
        status = "repeated bits"
        if prefix != 0xCF42:
            status += " (operand priority native gap)"
    if prefix == 0xCF23:
        status = "ENDXC (ordinary leaves, gas and depth native gaps)"
    if prefix in (0xCF20, 0xCF80):
        status = "inline stores"
    if byte in (0xCC, 0xCD) or 0xCF10 <= prefix <= 0xCF1F:
        status = "builder stores"
        if prefix in (0xCF19, 0xCF1D):
            status += " (source builder native gap)"
    if byte in (0xD8, 0xD9, *range(0xDC, 0xE3)) or prefix in (
        0xDB30,
        0xDB31,
        0xDB32,
        0xE304,
        0xE305,
        0xE308,
        0xE309,
    ):
        status = "control flow (initial returns, short continuations)"
    if prefix in (
        0xDB35,
        *range(0xDB3C, 0xDB40),
        *range(0xE300, 0xE304),
        0xE30D,
        0xE30E,
        0xE30F,
        0xE380,
        0xE3C0,
    ):
        status = "reference flow (cold children and residual code)"
    if prefix in (
        0xDA00,
        0xDB00,
        0xDB10,
        0xDB20,
        0xDB34,
        0xDB36,
        *range(0xDB38, 0xDB3C),
    ):
        status = "argument flow (short targets and captured callers)"
    if 0xF200 <= prefix <= 0xF2F0:
        status = "throw flow (initial exception continuation)"
    if 0xE4 <= byte <= 0xEB or 0xE314 <= prefix <= 0xE31B:
        status = "loop flow (countdown, alternate return and exception)"
    if 0xED40 <= prefix <= 0xEDC7 or 0xEDE0 <= prefix <= 0xEDE4:
        status = "control registers (single saved slot and mask reader)"
    if 0xEDF0 <= prefix <= 0xEDFB or prefix in (0xF000, 0xF100, 0xF140, 0xF180):
        status = "exit flow (saved returns and dictionary dispatch)"
    if 0xFA00 <= prefix <= 0xFA07:
        status = "variable integer loads and stores"
    if byte in (0xFE, 0xFF):
        status = "debug and code page selection (CP0, tracing disabled)"
    if prefix == 0xF2FF or byte == 0xF3:
        status = "catch flow (protected body and handler returns)"
    if byte in (0xEC, 0xEE) or prefix in (
        0xED00,
        0xED10,
        0xED11,
        0xED12,
        0xED1E,
        0xED1F,
    ):
        status = "closure flow (argument binding, return depth and code slices)"
    if 0xF940 <= prefix <= 0xF943:
        status = "data size (ordinary cell graphs and slice roots)"
    if prefix in (0xF800, 0xF801, 0xF807, 0xF80F):
        status = "gas flow (zero credit and default registers)"
    if (
        0xF820 <= prefix <= 0xF830
        or prefix == 0xF839
        or 0xF88100 <= int(start, 16) < 0xF881FF
        or 0xF890 <= prefix <= 0xF89A
    ):
        status = "parameter read (scalar c7 witnesses)"
    if prefix in (0xF840, 0xF841, 0xF860, 0xF861):
        status = "global tuple access (readback after GET or SET)"
    if 0xFA40 <= prefix <= 0xFA49 or 0xFA50 <= prefix <= 0xFA55:
        status = "message address (ordinary slices)"
        if prefix >= 0xFA52:
            status += " (native tail discrepancy)"
    if 0xF400 <= prefix <= 0xF407:
        status = "dictionary wrapper (tag and reference)"
    if int(start, 16) in {
        0xA90000,
        0xA92000,
        0xA93000,
        0xA98000,
        0xA9A000,
        0xA9B000,
        0xA9C000,
        0xA9D000,
        0xB7A900,
        0xB7A920,
        0xB7A980,
        0xB7A9A0,
        0xB7A9C0,
    }:
        status = "signed division (integer inputs)"
    if (
        prefix
        in (
            0xF832,
            0xF833,
            0xF835,
            0xF836,
            0xF837,
            0xF838,
            0xF83A,
            0xF83B,
            0xF83C,
            0xF880,
        )
        or 0xF83400 <= int(start, 16) <= 0xF83402
    ):
        status = "configuration query (fixed c7 projection)"
    if prefix in (
        0xF40A,
        0xF459,
        0xF462,
        0xF469,
        0xF474,
        0xF482,
        0xF48A,
        0xF492,
        0xF49A,
        0xF4A0,
        0xF4BC,
    ):
        status = "dictionary read (zero to two leaves)"
    if prefix in (
        0xF412,
        0xF41A,
        0xF422,
        0xF42A,
        0xF432,
        0xF43A,
        0xF441,
        0xF445,
        0xF449,
        0xF44D,
        0xF451,
        0xF455,
        0xF46D,
    ):
        status = "dictionary write (zero to two leaves)"
    if prefix in (
        0xF470,
        0xF471,
        0xF472,
        0xF473,
        0xF4A4,
        0xF4A8,
        0xF4A9,
        0xF4AA,
        0xF4AB,
        0xF4AC,
        0xF4B1,
        0xF4B5,
    ):
        status = "dictionary prefix (zero to two leaves)"
    if prefix in (0xDB40, 0xDB50):
        status = "child VM (one frame)"
    if prefix in (0xFB00, 0xFB02, 0xFB03, 0xFB04, 0xFB06, 0xFB07, 0xFB08):
        status = "output actions (single action)"
    if prefix in (
        0xF810,
        0xF811,
        0xF814,
        0xF815,
        0xF900,
        0xF901,
        0xF902,
        0xF903,
        0xF904,
        0xF916,
    ):
        status = "digest API (seed and SHA-2 fixtures)"
    if (
        0xF910 <= prefix <= 0xF915
        or 0xF920 <= prefix <= 0xF926
        or 0xB7F921 <= int(start, 16) <= 0xB7F925
    ):
        status = "public operations (signature and point fixtures)"
    if int(start, 16) in (
        *range(0xF93000, 0xF93004),
        *range(0xF93010, 0xF93019),
        *range(0xF93020, 0xF93029),
        0xF93030,
        0xF93031,
    ):
        status = "BLS API (public point and aggregate fixtures)"
    if 0xF93100 <= int(start, 16) <= 0xF93103 or 0xF93200 <= int(start, 16) <= 0xF93202:
        status = "extension API (PQ verification and Poseidon2 fixtures)"
    if assigned == "1" and status == "open":
        raise ValueError(("missing assigned interval", start))
    if assigned == "0":
        status = "unassigned"
    print(start, end, version, bits, "dispatch", status, sep="\t")
