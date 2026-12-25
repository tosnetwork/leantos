mod settlement;
use settlement::*;
use std::io::{self, BufRead};

fn fields(a: Amounts, packed: bool) -> [u128; 10] {
    [
        1,
        packed.into(),
        0,
        a.debit,
        a.net,
        a.mine,
        a.rest,
        a.reserve,
        a.cells,
        a.bits,
    ]
}

fn refusal(why: Reason, fine: u128) -> [u128; 10] {
    [1, 0, why as u128, 0, 0, 0, 0, fine, 0, 0]
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut input = line.split_ascii_whitespace();
        let mut read = || input.next().unwrap().parse::<u128>().unwrap();
        let (id, mode, balance, value) = (read(), read(), read(), read());
        let mut word = || u64::try_from(read()).unwrap();
        let p = Prices {
            lump: word(),
            bit: word(),
            cell: word(),
            first_frac: word().try_into().unwrap(),
        };
        let r = Request {
            balance,
            value,
            pay_fees: mode & 1 != 0,
            limit: word(),
        };
        let l = Limits {
            bits: word(),
            depth: word(),
            all_cells: word(),
            all_bits: word(),
        };
        assert!(mode <= 3 && in_range(&p, &r) && l.bits <= MAX_BITS);
        let ignore = mode & 2 != 0;
        let cap = allowance(&p, &r);
        let before = Book {
            balance,
            ..Book::default()
        };
        let mut done = false;
        for pos in 0..3 {
            let s = Seen {
                cells: word(),
                bits: word(),
                depth: word(),
            };
            let root = word();
            assert!(root <= 1024);
            if done {
                continue;
            }
            let (initial, end) = match end_reading(&p, &r, &l, cap, &s).unwrap() {
                Reading::Refused { why, fine } => {
                    (refusal(why, fine), Some(End::Refused { why, fine }))
                }
                Reading::ToPack(a) => (
                    fields(a, false),
                    (root != 1024).then(|| end_packing(&l, &before, &a, root).unwrap()),
                ),
            };
            let (last, b, code) = if let Some(e) = end {
                done = true;
                let last = match e {
                    End::Sent(a) => fields(a, true),
                    End::Refused { why, fine } => refusal(why, fine),
                };
                let code = match answer(&e, ignore) {
                    Answer::Sent => 0,
                    Answer::Skipped => 1,
                    Answer::Failed(reason) => reason as u128,
                };
                (last, finish(&before, ignore, &e).unwrap(), code)
            } else {
                ([0; 10], before, 99)
            };
            let row = [id, pos, cap.into()]
                .into_iter()
                .chain(initial)
                .chain(last)
                .chain([
                    b.balance,
                    b.fines,
                    b.collected,
                    b.forwarding,
                    b.reserve,
                    b.cells,
                    b.bits,
                    b.skipped,
                    code,
                ]);
            println!(
                "{}",
                row.map(|n| n.to_string()).collect::<Vec<_>>().join(" ")
            );
        }
        assert!(input.next().is_none());
    }
}
