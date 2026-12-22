// Reconstruct a public fixture prefix, then print the insertion witnesses.
use ark_ff::PrimeField;
use shielded_pool_circuit::{field::Fr, imt};

fn main() {
    let mut tree = imt::State::genesis();
    for input in std::env::args().skip(1) {
        let value: Fr = input.parse().unwrap();
        assert_eq!(value.into_bigint().to_string(), input);
        let (w, next) = tree.witness_for(&value).unwrap();
        println!(
            "{} {} {} {} {}",
            tree.root().into_bigint(),
            w.low_index,
            w.low_value.into_bigint(),
            w.low_next_index,
            w.low_next_value.into_bigint()
        );
        for path in [w.low_path, w.append_path] {
            for field in path {
                print!("{} ", field.into_bigint());
            }
            println!();
        }
        tree.apply(next);
    }
}
