type Result<T> = std::result::Result<T, HistoryBudgetExceeded>;

#[kani::proof]
fn admitted() {
    assert_eq!(usize::BITS, 64);
    let u: usize = kani::any();
    let k: usize = kani::any();
    let m: usize = kani::any();
    let mut used = u;
    let result = add(&mut used, k, m, "counter");
    let exact = u as u128 + k as u128;
    assert_eq!(result.is_ok(), exact <= m as u128, "admission");
    assert_eq!(
        used as u128,
        if result.is_ok() { exact } else { u as u128 },
        "final counter"
    );
    let wrap = u.wrapping_add(k);
    assert_eq!(result.is_ok(), wrap >= u && wrap <= m, "word model");
}

#[kani::proof]
fn reservations() {
    let u: usize = kani::any();
    let k: usize = kani::any();
    let m: usize = kani::any();
    let held: usize = kani::any();
    kani::assume(u as u128 + held as u128 <= m as u128);
    let mut used = u;
    let result = add(&mut used, k, m.saturating_sub(held), "workspace");
    assert_eq!(result.is_ok(), k <= m - held - u, "remaining");
    assert_eq!(used, if result.is_ok() { u + k } else { u }, "kept");
}
