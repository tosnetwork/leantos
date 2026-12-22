// The build extracts the actual method bodies from the selected TOS commit.
// Only the surrounding actor, storage and certificate containers are fixtures.
#include <array>
#include <cassert>
#include <coroutine>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <type_traits>
#include <vector>

namespace td {
using uint32 = std::uint32_t;
struct Bits256 : std::array<unsigned char, 32> {
  static Bits256 zero() { return {}; }
};
template <typename T> using Result = T;
struct Status {
  static int Error(const char *) { return 2; }
};
} // namespace td

#include "decision.inc"

unsigned votes(unsigned trace) {
  DecisionIndex index;
  unsigned out = 1;
  while (trace) {
    unsigned x = trace % 10 - 1;
    trace /= 10;
    assert(x <= 6);
    Decision d;
    d.kind = x == 6  ? DecisionKind::Skip
             : x < 3 ? DecisionKind::Notarize
                     : DecisionKind::Finalize;
    d.candidate.back() = x % 3;
    const auto verdict = index.check(d);
    if (verdict == Check::New)
      index.apply(d);
    out = 3 * out + (verdict == Check::New    ? 0
                     : verdict == Check::Same ? 1
                                              : 2);
  }
  return out;
}

struct Candidate {
  unsigned slot, hash;
  bool operator==(const Candidate &) const = default;
};
using MisbehaviorRef = int;
struct ConflictingCandidateAndCertificate {
  static int create() { return 2; }
};
struct Promise {
  int result = 1;
  void set_result(std::optional<int> value) { result = value.value_or(0); }
};
struct Request {
  Candidate id;
  std::optional<Candidate> parent;
  Promise promise;
};
struct Certificates {
  std::optional<Candidate> block;
  bool skipped = false;
  bool is_skipped() const { return skipped; }
  bool is_notarized() const { return block.has_value(); }
  auto notarized_block() const { return block; }
};
struct Slot {
  Certificates value;
  Certificates *state = &value;
};
struct Pool {
  std::map<unsigned, Slot> slots;
  Pool *state_ = this;
  Slot *slot_at(unsigned s) { return &slots[s]; }
  unsigned first_nonfinalized_slot_;
  std::optional<Candidate> last_finalized_block_;
  std::set<unsigned> skip_intervals_;
#define CHECK assert
#include "parent.inc"
#undef CHECK
};

unsigned parent(unsigned slot, unsigned after, unsigned first,
                unsigned occupied, unsigned evidence, unsigned mask) {
  // The production entry point CHECKs this before calling
  // maybe_resolve_request.
  if (after > slot)
    return 2;
  Pool pool;
  pool.first_nonfinalized_slot_ = first;
  Request r{{slot, 1}, {}, {}};
  if (after)
    r.parent = Candidate{after - 1, 1};
  if (first)
    pool.last_finalized_block_ =
        Candidate{first - 1, after == first ? evidence : 1};
  if (after > first && evidence)
    pool.slots[after - 1].value.block = Candidate{after - 1, evidence};
  if (occupied)
    pool.slots[slot].value.block = Candidate{slot, 2};
  // Reconstruct the pool's exclusive ends of contiguous skip runs.
  for (unsigned i = after; i < slot; ++i, mask >>= 1) {
    if (mask & 1) {
      pool.slots[i].value.skipped = true;
      pool.skip_intervals_.erase(i);
      pool.skip_intervals_.insert(i + 1);
    }
  }
  pool.maybe_resolve_request(r);
  return r.promise.result;
}

// Immediate completions with scripted errors exercise the actual order of
// intent -> signer -> signed record -> broadcast, without keys or networking.
namespace tos::health {
enum class Phase {
  IntentCancelled,
  IntentFailure,
  IntentCommitted,
  MissingSigner,
  SignFailure,
  Signed,
  SignedCommitCancelled,
  SignedCommitFailure,
  SignedCommitted
};
}
struct Observation {
  void finish(tos::health::Phase) {}
  void observe(tos::health::Phase) {}
};
enum class ErrorCode { cancelled, failure };
enum class VoteCastOutcome { Submitted };
struct PersistOwnVoteIntent {};
struct PersistOwnSignedVote {};
struct Result {
  bool failed;
  bool is_error() const { return failed; }
  int ok() const { return 1; }
  Result error() const { return *this; }
  ErrorCode code() const { return ErrorCode::failure; }
  Result wrap() const { return *this; }
  bool await_ready() const noexcept { return true; }
  void await_suspend(std::coroutine_handle<>) const noexcept {}
  Result await_resume() const { return *this; }
};
struct Silent {
  template <typename T> Silent operator<<(const T &) { return {}; }
};
struct Task {
  struct promise_type {
    Task get_return_object() { return {}; }
    std::suspend_never initial_suspend() { return {}; }
    std::suspend_never final_suspend() noexcept { return {}; }
    void return_value(VoteCastOutcome) {}
    void unhandled_exception() { std::abort(); }
  };
};
struct Bus {
  unsigned fault;
  unsigned flags = 0;
  bool intent = false, durable = false;
  void *pq_signer = nullptr;
  Bus *operator->() { return this; }
  Bus &owning_bus() { return *this; }
  template <typename T, typename... Args> Result publish(Args...) {
    if constexpr (std::is_same_v<T, PersistOwnVoteIntent>) {
      intent = fault != 1;
      return {!intent};
    } else {
      static_assert(std::is_same_v<T, PersistOwnSignedVote>);
      assert(flags == 1);
      durable = fault != 3;
      return {!durable};
    }
  }
  struct Signature {
    Signature clone() const { return {}; }
  };
  std::optional<Signature> sign_vote(int) {
    assert(intent);
    flags |= 1;
    if (fault == 2)
      return {};
    return Signature{};
  }
  void apply_own_vote(int, Signature, bool, bool broadcast, Observation) {
    assert(durable && broadcast);
    flags |= 2;
  }
  Task cast(int vote, Observation observation) {
#define LOG(level)                                                             \
  Silent {}
#include "cast.inc"
#undef LOG
  }
};

int main() {
  unsigned key, mode, t;
  while (std::cin >> key >> mode >> t) {
    unsigned result;
    if (mode == 0)
      result = votes(t);
    else if (mode == 1) {
      unsigned a, f, o, e, m;
      if (!(std::cin >> a >> f >> o >> e >> m))
        return 2;
      result = parent(t, a, f, o, e, m);
    } else if (mode == 3) {
      Bus bus{t};
      bus.cast(1, {});
      result = bus.flags;
    } else
      return 2;
    std::cout << key << ' ' << result << '\n';
  }
}
