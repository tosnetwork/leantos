#include <iostream>
#include <string>

#include "tos/quorum.h"

#ifndef __SIZEOF_INT128__
#error "Both 128-bit and portable arithmetic are required for this comparison"
#endif

int main(int argc, char **argv) {
  for (int i = 1; i < argc; ++i) {
    const auto weight = std::stoull(argv[i]);
    std::cout << weight << ' ' << tos::quorum_threshold(weight) << '\n';
  }
}
