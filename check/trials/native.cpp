#include "send-settlement.h"

#include <array>
#include <cstdlib>
#include <iostream>
#include <string>

using namespace block::settlement;

static void put(Amount value) {
  if (value >= 10) {
    put(value / 10);
  }
  std::cout << static_cast<char>('0' + value % 10);
}

static void fields(const Ending &e) {
  for (Amount n : std::array<Amount, 10>{
           e.fits, e.packed, static_cast<unsigned>(e.code), e.debit, e.net,
           e.mine, e.rest, e.fine, e.cells, e.bits}) {
    put(n);
    std::cout << ' ';
  }
}

static Amount amount(const std::string &s) {
  Amount n = 0;
  for (char c : s) {
    if (c < '0' || c > '9')
      std::exit(1);
    Amount next;
    if (n > ~Amount{0} / 10 || !checked_add(n * 10, c - '0', next))
      std::exit(1);
    n = next;
  }
  return n;
}

int main() {
  std::uint64_t id, mode, limit;
  std::string balance, value;
  Prices p{};
  Limits l{};
  while (std::cin >> id >> mode >> balance >> value >> p.lump >> p.bit >>
         p.cell >> p.first_frac >> limit >> l.bits >> l.depth >> l.all_cells >>
         l.all_bits) {
    const Request request{amount(balance), amount(value), (mode & 1) != 0,
                          limit};
    if (!in_range(p, request) || l.bits > kMaxBits || mode > 3)
      return 1;
    const auto cap = allowance(p, request);
    Book before{};
    before.balance = request.balance;
    bool stopped = false;
    for (unsigned pos = 0; pos < 3; ++pos) {
      Seen s{};
      std::uint64_t root;
      if (!(std::cin >> s.cells >> s.bits >> s.depth >> root) || root > 1024) {
        return 1;
      }
      if (stopped) {
        continue;
      }
      auto e = end_reading(p, request, l, cap, s);
      if (!e.fits)
        return 1;
      std::cout << id << ' ' << pos << ' ' << cap << ' ';
      fields(e);
      Book b = before;
      unsigned code = 99;
      if (e.code == Code::sent && root == 1024) {
        fields({});
      } else {
        if (e.code == Code::sent) {
          e = end_packing(l, before, e, root);
        }
        fields(e);
        if (!finish(before, mode & 2, e, b)) {
          return 1;
        }
        code = static_cast<unsigned>(answer(e.code, mode & 2));
        stopped = true;
      }
      for (Amount n : {b.balance, b.fines, b.collected, b.forwarding, b.reserve,
                       b.cells, b.bits, b.skipped}) {
        put(n);
        std::cout << ' ';
      }
      std::cout << code << '\n';
    }
  }
  return std::cin.eof() ? 0 : 1;
}
