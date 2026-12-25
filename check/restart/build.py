"""Build the process-restart driver from a trusted, pinned TOS Ninja build."""

import shlex
import subprocess
import sys
from pathlib import Path

build, src, out = (Path(p).resolve() for p in sys.argv[1:])
test = src / "test/validator/consensus/test-signing-ledger.cpp"
commands = subprocess.check_output(
    ["ninja", "-t", "commands", "test-signing-ledger"], cwd=build, text=True
).splitlines()
[compile_line] = [
    shlex.split(line) for line in commands if line.endswith(" -c " + str(test))
]
link = shlex.split(commands[-1].split(" && ")[1])
text = test.read_text()
start = text.index("    co_await test_absent_and_untrusted();")
end = text.index("    co_return td::Unit{};", start)
body = """
    const auto dir = std::string("signing-ledger");
    const bool first = std::getenv("LEANTOS_FIRST") != nullptr;
    if (first) {
      require(create_ledger(dir, validator_).is_ok(), "create");
    }
    auto ledger = td::actor::create_actor<SigningLedger>("durable", dir);
    auto admission = co_await admit(ledger.get(), fill(0x02));
    require(!admission->fenced, "admitted");
    if (first) {
      require(admission->decisions.empty(), "fresh ledger");
      require((co_await reserve(admission, notar(5, 0xA))).result == ReserveResult::Reserved, "reserved");
      std::_Exit(77);
    }
    require(admission->decisions.size() == 1, "one decision");
    auto same = co_await reserve(admission, notar(5, 0xA));
    require(same.result == ReserveResult::AlreadyDecided && same.seq == 0, "retry");
    require((co_await reserve(admission, notar(5, 0xB))).result == ReserveResult::Conflict, "conflict");
    std::puts("LEANTOS recovered 1 retry 1 refused 1");
    std::fflush(stdout);
"""
text = text[:start] + body + text[end:]
text = (
    text[: text.index("  test_index();")]
    + text[text.index("  // One thread and virtual time:") :]
)
source = out / "restart.cpp"
source.write_text(text)
obj = out / "restart.o"
original = compile_line[compile_line.index("-o") + 1]
subprocess.run(
    [
        *compile_line[: compile_line.index("-MD")],
        "-I",
        test.parent,
        "-c",
        source,
        "-o",
        obj,
    ],
    cwd=build,
    check=True,
)
link[link.index(original)] = str(obj)
link[link.index("-o") + 1] = str(out / "restart")
subprocess.run(link, cwd=build, check=True)
