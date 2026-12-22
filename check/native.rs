// Only the unused admission helpers need these crate-level error definitions.
#[macro_export]
macro_rules! fail {
    ($($message:tt)*) => {
        return Err(())
    };
}
type Result<T> = std::result::Result<T, ()>;

#[allow(dead_code, unused_imports)]
mod quorum;

fn main() {
    for arg in std::env::args().skip(1) {
        let t = arg.parse::<u64>().expect("weight");
        println!("{} {}", t, quorum::quorum_threshold(t));
    }
}
