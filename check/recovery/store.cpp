// Single writer in a fresh, private directory. Guards read the last committed
// batch.
#include <cstdlib>
#include <iostream>
#include <string>

#include "td/db/RocksDb.h"

int main(int argc, char **argv) {
  auto db = td::RocksDb::open("store").move_as_ok();
  if (argc == 2 && std::string(argv[1]) == "read") {
    db.for_each([](td::Slice key, td::Slice value) {
        std::cout << key.str() << '\t' << value.str() << '\n';
        return td::Status::OK();
      }).ensure();
    return 0;
  }
  if (argc != 1) {
    return 1;
  }
  std::string line;
  while (std::getline(std::cin, line)) {
    if (line != "begin") {
      return 2;
    }
    db.begin_write_batch().ensure();
    bool ok = true;
    while (std::getline(std::cin, line) && !line.starts_with("end ")) {
      auto split = line.find('\t');
      if (split == std::string::npos || split < 2) {
        return 3;
      }
      auto key = line.substr(1, split - 1);
      auto value = line.substr(split + 1);
      if (line[0] == '?') {
        std::string got;
        auto status = db.get(key, got).move_as_ok();
        ok &= value.empty()
                  ? status == td::KeyValueReader::GetStatus::NotFound
                  : status == td::KeyValueReader::GetStatus::Ok && got == value;
      } else if (line[0] == '+' && !value.empty()) {
        db.set(key, value).ensure();
      } else if (line[0] == '-') {
        db.erase(key).ensure();
      } else {
        return 4;
      }
    }
    if (!ok) {
      db.abort_write_batch().ensure();
      std::cout << "skip" << std::endl;
      continue;
    }
    if (line == "end before") {
      std::_Exit(81);
    }
    if (line != "end commit" && line != "end after" && line != "end flush") {
      return 5;
    }
    db.commit_write_batch().ensure();
    if (line == "end after") {
      std::_Exit(82);
    }
    if (line == "end flush") {
      db.flush_wal(true).ensure();
      db.flush().ensure();
      std::_Exit(83);
    }
    std::cout << "applied" << std::endl;
  }
}
