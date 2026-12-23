#include <iostream>
#include <string>
#include <vector>

#include "td/utils/base64.h"
#include "vm/boc-compression.h"
#include "vm/boc.h"

int main(int argc, char **argv) {
  if (argc != 2) {
    return 2;
  }
  const std::string mode(argv[1]);
  if (mode != "pack" && mode != "unpack") {
    return 2;
  }
  std::string line;
  while (std::getline(std::cin, line)) {
    if (line.empty() || line.size() > 65536) {
      return 3;
    }
    auto bytes = td::base64_decode(line);
    if (bytes.is_error()) {
      return 4;
    }
    auto decoded = mode == "pack"
                       ? vm::std_boc_deserialize_multi(td::Slice(bytes.ok()), 3)
                       : vm::boc_decompress(td::Slice(bytes.ok()), 65536);
    if (decoded.is_error()) {
      return 5;
    }
    auto roots = decoded.move_as_ok();
    if (roots.empty() || roots.size() > 3) {
      return 6;
    }
    for (const auto &root : roots) {
      std::cout << root->get_depth() << '/' << root->get_hash().to_hex() << ',';
    }
    if (mode == "pack") {
      for (auto algo : {vm::CompressionAlgorithm::BaselineLZ4,
                        vm::CompressionAlgorithm::ImprovedStructureLZ4}) {
        auto encoded = vm::boc_compress(roots, algo);
        if (encoded.is_error()) {
          return 7;
        }
        std::cout << ' ' << td::base64_encode(encoded.ok().as_slice());
      }
    }
    std::cout << '\n';
  }
  return std::cin.eof() && std::cout ? 0 : 8;
}
