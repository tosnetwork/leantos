#[kani::proof]
#[kani::solver(kissat)]
fn shared_threshold() {
    let total: u64 = kani::any();
    let t = u128::from(total);
    let expected = BRIDGE_EXPR;
    assert!(expected <= u128::from(u64::MAX));
    let q = crate::quorum::quorum_threshold(total);
    assert_eq!(u128::from(q), expected);
    assert!(3 * u128::from(q) >= 2 * t);
    assert!(q == 0 || 3 * (u128::from(q) - 1) < 2 * t);
    assert!(q <= total);
}
