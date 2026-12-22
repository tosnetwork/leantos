mod cp0_table;
mod opcode_table;

use opcode_table::{dispatch, lookup, Kind};

fn main() {
    let mut next = 0;
    for row in cp0_table::CP0 {
        assert_eq!(next, row.start);
        assert!(row.start < row.end);
        for prefix in row.start..row.end {
            assert_eq!(lookup(prefix).start, row.start);
        }
        println!(
            "{:06x}\t{}\t{}\t{}",
            row.start,
            u8::from(row.kind != Kind::Dummy),
            row.tot_bits,
            row.version
        );
        for v in [16, 17, i32::from(row.version.saturating_sub(1))] {
            for b in [1, 8, 16, 24] {
                let prefix = row.start & (0xffffff_u32 << (24 - b));
                let (gas, ok) = dispatch(prefix, b, v);
                eprintln!("{}", 2 * gas + i64::from(ok));
            }
        }
        next = row.end;
    }
    assert_eq!(next, 1 << 24);
}
