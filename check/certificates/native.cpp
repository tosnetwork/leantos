// Supply only the types and lookups needed by the pre-verification excerpt.
#include <cstdint>
#include <iostream>
#include <sstream>
#include <vector>

#include "tos/quorum.h"

#define PSTRING() std::ostringstream()

using tos::ValidatorWeight;
namespace td {
using uint32 = std::uint32_t;
struct Status {
  template <class T> static std::uint64_t Error(const T &) { return 0; }
};
} // namespace td
struct Member {
  unsigned idx;
  ValidatorWeight weight;
};
struct Bus {
  std::vector<Member> validator_set;
  ValidatorWeight total_weight;
};
struct PeerValidatorId {
  unsigned id;
  Member get_using(const Bus &bus) const { return bus.validator_set.at(id); }
};
struct VoteSignature {
  unsigned who_;
  int signature_;
  VoteSignature *operator->() { return this; }
};
struct Set {
  std::vector<VoteSignature> votes_;
};
std::uint64_t evaluate(Set &set, const Bus &bus) {
#include "certificate.inc"
  return 2 * voted_weight + 2;
}
int main() {
  std::uint64_t key, total;
  unsigned n, m;
  while (std::cin >> key >> n >> total) {
    Bus bus{{}, total};
    for (unsigned i = 0; i < n; i++) {
      ValidatorWeight weight;
      std::cin >> weight;
      bus.validator_set.push_back({i, weight});
    }
    Set set;
    std::cin >> m;
    for (unsigned i = 0; i < m; i++) {
      unsigned id;
      std::cin >> id;
      set.votes_.push_back({id, 0});
    }
    std::cout << key << " " << evaluate(set, bus) << "\n";
  }
}
