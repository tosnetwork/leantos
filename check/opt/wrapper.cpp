#include "tos/quorum.h"
extern "C" std::uint64_t threshold(std::uint64_t t) {
  return tos::quorum_threshold(t);
}
