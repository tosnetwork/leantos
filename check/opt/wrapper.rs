#![allow(unused_imports, dead_code)]
pub type Result<T> = core::result::Result<T, ()>;
#[macro_export]
macro_rules! fail {
    ($msg:expr) => {
        return Err(())
    };
}
mod quorum;
#[no_mangle]
pub extern "C" fn threshold(t: u64) -> u64 {
    quorum::quorum_threshold(t)
}
