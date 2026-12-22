"""A deliberately small unsigned, exact LLVM fragment for the quorum pilot."""

import re
import shlex

from z3 import And, If, IntVal


def need(ok, token):
    if not ok:
        raise ValueError(f"outside the threshold fragment: {token}")


def translate(text, total):
    headers = re.findall(r"^define .*?@threshold\(.*$", text, re.MULTILINE)
    need(len(headers) == 1, headers)
    header = headers[0]
    m = re.fullmatch(
        r"define (?:dso_local|noundef) (?:range\(i64 0, (-?\d+)\) )?"
        r"i64 @threshold\(i64 noundef (%\w+)\) (?:local_unnamed_addr |unnamed_addr )?"
        r"#0 (?:personality ptr @__gxx_personality_v0 )?\{",
        header,
    )
    need(m, header)
    upper, name = m.groups()
    attrs = re.findall(r"^attributes #0 = \{ (.+) \}$", text, re.MULTILINE)
    need(len(attrs) == 1, attrs)
    for attr in shlex.split(attrs[0]):
        need(
            attr
            in {
                "mustprogress",
                "nofree",
                "norecurse",
                "nosync",
                "nounwind",
                "willreturn",
                "memory(none)",
                "uwtable",
                "nonlazybind",
                "min-legal-vector-width=0",
                "no-trapping-math=true",
                "stack-protector-buffer-size=8",
                "target-cpu=x86-64",
                "target-features=+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87",
                "tune-cpu=generic",
                "probe-stack=inline-asm",
            },
            attr,
        )
    body, end, _ = text.split(header, 1)[1].partition("\n}")
    need(end, header)
    lines = [line.partition(";")[0].strip() for line in body.splitlines()]
    lines = [line for line in lines if line]
    if lines[0].endswith(":"):
        lines.pop(0)
    env = {name: (64, total)}
    checks = []

    def read(token, w):
        if token.isdecimal():
            need(int(token) < 1 << w, token)
            return IntVal(int(token))
        need(token in env and env[token][0] == w, token)
        return env[token][1]

    # Source and target must both stay within exact unsigned arithmetic.
    # Require even unflagged operations and truncations to be lossless.
    while lines:
        line = lines.pop(0)
        if line.startswith("ret i64 "):
            need(not lines, lines)
            result = read(line.removeprefix("ret i64 "), 64)
            if upper is not None:
                checks.append(result < int(upper) % (1 << 64))
            return result, And(*checks)
        if line.startswith("br "):
            branch = re.fullmatch(
                r"br i1 (%\w+), label %([.\w]+), label %([.\w]+)", line
            )
            need(branch, line)
            cond, yes, no = branch.groups()
            # The skipped EH blocks are unreachable only if this obligation holds.
            checks.append(read(cond, 1) == 0)
            need(lines[0] == yes + ":" and lines.count(no + ":") == 1, line)
            lines = lines[lines.index(no + ":") + 1 :]
            continue
        dest, sep, expr = line.partition(" = ")
        need(sep and re.fullmatch(r"%[.\w]+", dest) and dest not in env, line)
        if expr.startswith("icmp "):
            cmp = re.fullmatch(r"icmp ugt i128 (%\w+), (\d+)", expr)
            need(cmp, line)
            env[dest] = (1, If(read(cmp[1], 128) > read(cmp[2], 128), 1, 0))
            continue
        m = re.fullmatch(
            r"(add|mul|udiv|urem|shl|trunc|zext) ((?:(?:nuw|nsw|nneg) )*)i(8|64|128) ([.%\w]+)(?:, | to i)([.%\w]+)",
            expr,
        )
        need(m, line)
        op, flags, width, lhs, rhs = m.groups()
        flags = set(flags.split())
        w = int(width)
        a = read(lhs, w)
        if op in ("trunc", "zext"):
            need(" to i" in expr and rhs in ("8", "64", "128"), line)
            dst = int(rhs)
            need(dst < w if op == "trunc" else dst > w, line)
            need(flags <= ({"nuw", "nsw"} if op == "trunc" else {"nneg"}), line)
            value = a
            if flags & {"nneg", "nsw"}:
                checks.append(a < 1 << (min(w, dst) - 1))
        else:
            need(", " in expr and flags <= {"nuw", "nsw"}, line)
            dst = w
            b = read(rhs, w)
            if op in ("udiv", "urem"):
                need(not flags and rhs.isdecimal() and int(rhs) > 0, line)
                value = a / b if op == "udiv" else a % b
            elif op == "shl":
                need(rhs.isdecimal() and int(rhs) < w, line)
                value = a * (1 << int(rhs))
            elif op == "mul":
                need(lhs.isdecimal() or rhs.isdecimal(), line)
                value = a * b
            else:
                value = a + b
            if "nsw" in flags:
                checks.extend(x < 1 << (w - 1) for x in (a, b, value))
        checks.extend((value >= 0, value < 1 << dst))
        env[dest] = (dst, value)
    raise ValueError("missing return")
