// Compile the two production rules and the write/sign gates of authorize_outcome.
// Storage, serialization and signer are deterministic test doubles.
use std::cell::Cell;
use std::io::{self, BufRead};
use std::time::Instant;

mod decision_rule;
mod parent_rule;
use parent_rule::{parent_status, CertifiedSlots, ParentStatus};

fn vote(mut trace: u32) -> u32 {
    let mut seen = Vec::<u8>::new();
    let mut out = 1;
    while trace != 0 {
        let x = (trace % 10) as u8 - 1;
        trace /= 10;
        let mut verdict = 0;
        for &y in &seen {
            let mut a = [0; 32];
            let mut b = [0; 32];
            a[31] = x % 3;
            b[31] = y % 3;
            let allowed = decision_rule::may_sign_both(
                (x / 3, (x != 6).then_some(&a)),
                (y / 3, (y != 6).then_some(&b)),
                x == y,
            );
            verdict = verdict.max(if !allowed {
                2
            } else if x == y {
                1
            } else {
                0
            });
        }
        if verdict == 0 {
            seen.push(x);
        }
        out = out * 3 + verdict;
    }
    out
}

struct View {
    slot: u32,
    after: u32,
    first: u32,
    occupied: u32,
    evidence: u32,
    mask: u32,
}
impl CertifiedSlots for View {
    type Hash = u32;
    fn first_non_finalized(&self) -> u32 {
        self.first
    }
    fn last_finalized(&self) -> Option<(u32, u32)> {
        self.first.checked_sub(1).map(|s| {
            (
                s,
                if self.first == self.after {
                    self.evidence
                } else {
                    1
                },
            )
        })
    }
    fn notarized(&self, s: u32) -> Option<u32> {
        if s == self.slot {
            return (self.occupied == 1).then_some(2);
        }
        assert_eq!(Some(s), self.after.checked_sub(1));
        (self.evidence != 0).then_some(self.evidence)
    }
    fn skipped(&self, s: u32) -> bool {
        self.mask.checked_shr(s - self.after).unwrap_or(0) & 1 != 0
    }
}
fn parent(v: View) -> u32 {
    let p = v.after.checked_sub(1).map(|s| (s, &1));
    match parent_status(&v, v.slot, &1, p) {
        ParentStatus::Ready => 0,
        ParentStatus::Wait => 1,
        ParentStatus::Reject(_) => 2,
    }
}

type Result<T> = std::result::Result<T, ()>;
macro_rules! fail {
    ($msg:literal) => {
        return Err(())
    };
}
enum Written {
    Durable,
    Pending(()),
}
#[derive(Clone)]
struct Record {
    signed: Option<Vec<u8>>,
    decision: (),
}
#[allow(dead_code)]
struct PendingWrite {
    record: Record,
    slot_key: String,
    result: (),
}
struct Header {
    binding: (),
}
struct State {
    pending: Option<PendingWrite>,
    header: Header,
}
struct Signer {
    fault: u32,
    flags: Cell<u32>,
    intent: Cell<bool>,
}
impl Signer {
    fn sign(&self, _: &()) -> Result<Vec<u8>> {
        assert!(self.intent.get());
        self.flags.set(1);
        if self.fault == 2 {
            Err(())
        } else {
            Ok(vec![1])
        }
    }
}
fn encode(record: &Record) -> Result<bool> {
    Ok(record.signed.is_some())
}
struct Coordinator {
    signer: Signer,
    durable: Cell<bool>,
}
impl Coordinator {
    fn preimage(_: &(), _: &()) -> Result<()> {
        Ok(())
    }
    fn live(&self, _: &mut State) -> Result<()> {
        Ok(())
    }
    fn checkpoint(&self, _: &str) -> Result<()> {
        Ok(())
    }
    fn write(&self, _: String, signed: bool) -> Result<Written> {
        if self.signer.fault == (if signed { 3 } else { 1 }) {
            return Ok(Written::Pending(()));
        }
        if signed {
            self.durable.set(true)
        } else {
            self.signer.intent.set(true)
        }
        Ok(Written::Durable)
    }
    fn commit(&self, _: &mut State, _: String, _: Record) -> Result<()> {
        Ok(())
    }
    #[allow(unused_variables, unused_assignments)]
    fn cast(&self) -> Result<Vec<u8>> {
        let mut state = State {
            pending: None,
            header: Header { binding: () },
        };
        let mut record = Record {
            signed: None,
            decision: (),
        };
        let k = String::new();
        let slot_key = String::new();
        let (intent_elapsed, signing_elapsed, signed_elapsed, deferred, refused);
        let production = false;
        include!("authorize.inc")
    }
}
fn effects(fault: u32) -> u32 {
    let c = Coordinator {
        signer: Signer {
            fault,
            flags: Cell::new(0),
            intent: Cell::new(false),
        },
        durable: Cell::new(false),
    };
    let released = c.cast().is_ok();
    assert!(!released || c.durable.get());
    c.signer.flags.get() | (u32::from(released) << 1)
}
fn main() {
    for line in io::stdin().lock().lines() {
        let row: Vec<u32> = line
            .unwrap()
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        let value = match row[1..] {
            [0, x] => vote(x),
            [1, slot, after, first, occupied, evidence, mask] => parent(View {
                slot,
                after,
                first,
                occupied,
                evidence,
                mask,
            }),
            [3, fault] => effects(fault),
            _ => panic!("bad row"),
        };
        println!("{} {}", row[0], value);
    }
}
