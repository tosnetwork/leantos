// Compile this against the production header and the upstream proof type shim.
#include <cassert>
#include <cstdint>

#include "tos/quorum.h"

extern "C" std::uint64_t nondet_ulong();

extern "C" void shared_threshold() {
  const auto total = nondet_ulong();
  const __uint128_t t = total;
  const __uint128_t expected = BRIDGE_EXPR;
  assert(expected <= UINT64_MAX);
  const auto q = tos::quorum_threshold(total);
  assert(q == expected);
  assert(3 * __uint128_t{q} >= 2 * t);
  assert(q == 0 || 3 * (__uint128_t{q} - 1) < 2 * t);
  assert(q <= t);
}
