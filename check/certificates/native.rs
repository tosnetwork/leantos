#[macro_export]
macro_rules! fail {
    ($($message:tt)*) => {
        return Err(())
    };
}
type Result<T> = std::result::Result<T, ()>;

#[allow(dead_code, unused_imports)]
mod quorum;

use quorum as rtos_block;
use std::io::{self, BufRead};

type ValidatorWeight = u64;
include!("threshold.rs");
include!("session.rs");

struct SessionDescription {
    weights: Vec<u64>,
    total_weight: u64,
}
impl SessionDescription {
    fn get_node_weight(&self, i: Index) -> u64 {
        self.weights[i.0 as usize]
    }
    fn get_total_nodes(&self) -> usize {
        self.weights.len()
    }
}
#[derive(Clone, Copy)]
struct Index(u32);
impl Index {
    fn value(self) -> u32 {
        self.0
    }
}
struct VoteSignature {
    validator_idx: Index,
}
impl VoteSignature {
    fn from_tl(id: &u32) -> Self {
        Self {
            validator_idx: Index(*id),
        }
    }
}
fn evaluate(desc: &SessionDescription, votes_vec: &[u32]) -> Result<u64> {
    include!("certificate.inc")
}
fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut args = line.split_whitespace().map(|v| v.parse::<u64>().unwrap());
        let key = args.next().unwrap();
        let n = args.next().unwrap();
        let total = args.next().unwrap();
        let weights = args.by_ref().take(n as usize).collect();
        let m = args.next().unwrap();
        let ids: Vec<_> = args.map(|v| u32::try_from(v).unwrap()).collect();
        assert_eq!(m as usize, ids.len());
        let desc = SessionDescription {
            weights,
            total_weight: total,
        };
        println!("{} {}", key, evaluate(&desc, &ids).unwrap_or(0));
    }
}
