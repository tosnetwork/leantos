import Division

/- The reader returns one allowance for a fixed price, balance and value.
   Layouts, including packing success and root size, are external observations. -/
namespace Layouts
open Transfer Transfer.Printed

structure Input where
  p : MsgPrices
  l : Limits
  b : Book
  value : Nat
  pay : Bool
  ignore : Bool
  read : Nat

def Valid (i : Input) : Prop :=
  ∃ divide, Division.ShareCheck divide ∧ i.p.cell < 2^48 ∧ i.l.cells ≤ 2^13 ∧
    Nonempty (Division.Trace divide (funds.apply [i.pay.toNat, i.b.balance, i.value])
      (look.apply [i.p.cell]) i.l.cells i.read)

/-- Split a single attempt at the point where the caller supplies the read budget. -/
def step (i : Input) (x : Layout) : Option End :=
  let cost := fine.apply [look.apply [i.p.cell], i.read, x.cells]
  if tooBig.apply [i.read, x.cells, i.l.bits, x.bits, i.l.depth, x.depth] = 1 then
    some (.refused .tooBig cost)
  else match Division.afterRead i.p i.b.balance i.value i.pay i.read x.cells x.bits with
    | .refused _ amount => some (.refused .unpaid amount)
    | .sent debit net mine rest reserve => match x.root with
      | none => none
      | some root =>
        let cells := sum.apply [x.cells, 1]
        let bits := sum.apply [x.bits, root]
        if tooMuch.apply [i.l.allCells, i.b.cells, cells, i.l.allBits, i.b.bits, bits] = 1 then
          some (.refused .tooMuch cost)
        else some (.sent debit net mine rest reserve cells bits)

def run (i : Input) : List Layout → Option (End × Book × Nat)
  | [] => none
  | x :: xs => match step i x with
    | none => run i xs
    | some e => some (e, finished i.b i.ignore e)

def publish (i : Input) (e : End) : End × Book × Nat :=
  let (next, result) := i.b.finish i.ignore e
  (e, next, Transfer.Printed.Result.number result)

theorem single (i : Input) (v : Valid i) (x : Layout) :
    step i x = attempt i.p i.l i.b i.value i.pay x := by
  obtain ⟨_, verified, hp, hl, ⟨t⟩⟩ := v
  have he : look.apply [i.p.cell] < 2^30 := by
    change i.p.cell / 65536 / 4 < 2^30
    omega
  have h := Division.substitute verified t he hl
  rw [← allowed_eq] at h
  rw [← attempt_is_printed]
  unfold step
  rw [h]
  rfl

theorem whole (i : Input) (v : Valid i) (xs : List Layout) :
    run i xs = (firstEnd i.p i.l i.b i.value i.pay xs).map (publish i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [run, single i v, firstEnd]
    cases attempt i.p i.l i.b i.value i.pay x with
    | none => exact ih
    | some e => simp [finish_is_printed, publish]

/-- Both directions matter. A terminating layout cannot be skipped and an
    exhausted list without a terminating layout does not fabricate a result. -/
theorem selection (i : Input) (v : Valid i) (xs : List Layout) (e : End) (b : Book) (code : Nat) :
    run i xs = some (e, b, code) ↔
      publish i e = (e, b, code) ∧
      ∃ pre x post, xs = pre ++ x :: post ∧
        (∀ y ∈ pre, attempt i.p i.l i.b i.value i.pay y = none) ∧
        attempt i.p i.l i.b i.value i.pay x = some e := by
  rw [whole i v, ← firstEnd_is_first]
  cases firstEnd i.p i.l i.b i.value i.pay xs with
  | none => simp
  | some a =>
    constructor
    · intro h
      have same : a = e := congrArg Prod.fst (Option.some.inj h)
      subst a
      exact ⟨Option.some.inj h, rfl⟩
    · rintro ⟨h, eq⟩
      cases eq
      exact congrArg some h

theorem exhausted (i : Input) (v : Valid i) (xs : List Layout) :
    run i xs = none ↔ ∀ x ∈ xs, attempt i.p i.l i.b i.value i.pay x = none := by
  induction xs with
  | nil => simp [run]
  | cons x xs ih =>
    rw [run, single i v]
    cases h : attempt i.p i.l i.b i.value i.pay x <;> simp [h, ih]

theorem conservation (i : Input) (v : Valid i) (rate : i.p.firstFrac ≤ 65536)
    (xs : List Layout) (e : End) (b : Book) (code : Nat)
    (h : run i xs = some (e, b, code)) :
    b.balance + b.fines + b.forwarding + e.net =
      i.b.balance + i.b.fines + i.b.forwarding := by
  obtain ⟨pub, _, x, _, _, _, atX⟩ := (selection i v xs e b code).mp h
  have same : (i.b.finish i.ignore e).1 = b := congrArg (fun z => z.2.1) pub
  rw [← same]
  exact finish_conserves i.b i.ignore e (attempt_sound i.p rate i.l i.b i.value i.pay x e atX)


/-- The trace precondition admits every mathematical budget in the stated
    domain, including free cells and a fully funded limit. -/
theorem valid_iff (i : Input) :
    Valid i ↔ i.p.cell < 2^48 ∧ i.l.cells ≤ 2^13 ∧
      i.read = allowance i.p.look i.l.cells (lookFunds i.pay i.b.balance i.value) := by
  constructor
  · rintro ⟨_, verified, hp, hl, ⟨t⟩⟩
    have he : look.apply [i.p.cell] < 2^30 := by
      change i.p.cell / 65536 / 4 < 2^30
      omega
    exact ⟨hp, hl, by simpa only [look_eq, funds_eq] using Division.substitute verified t he hl⟩
  · rintro ⟨hp, hl, h⟩
    let f := funds.apply [i.pay.toNat, i.b.balance, i.value]
    let e := look.apply [i.p.cell]
    exact ⟨Nat.div, Division.naturalShare, hp, hl,
      ⟨⟨f, e, share.apply [f,e], by
        dsimp [f,e]
        rw [allowed_eq, look_eq, funds_eq, h], fun _ _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩⟩⟩

theorem retry (i : Input) (v : Valid i) (pre rest : List Layout) (h : run i pre = none) :
    run i (pre ++ rest) = run i rest := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    have hx := (exhausted i v _).mp h x (by simp)
    rw [List.cons_append, run, single i v, hx]
    apply ih
    rw [run, single i v, hx] at h
    exact h

/-- A caller can discard every suffix once a layout has ended. -/
theorem stop (i : Input) (v : Valid i) (pre rest : List Layout) (x : Layout) (e : End)
    (h : run i pre = none) (atX : attempt i.p i.l i.b i.value i.pay x = some e) :
    run i (pre ++ x :: rest) = some (publish i e) := by
  rw [retry i v _ _ h, run, single i v, atX]
  simp [finish_is_printed, publish]

/-- Project the selected layout to send. Its non-root size must be the one
    used by send. Total-size refusals have no corresponding send branch. -/
theorem projection {A : Type} (p : Prices A) (self : A) (s : Send A)
    (l : Limits) (b : Book) (read : Nat)
    (v : Valid ⟨p.route s.dst, l, b, s.value, s.payFees, s.ignoreErrors, read⟩)
    (xs : List Layout) (e : End) (next : Book) (code : Nat)
    (h : run ⟨p.route s.dst, l, b, s.value, s.payFees, s.ignoreErrors, read⟩ xs =
      some (e, next, code)) :
    ∃ pre x post, xs = pre ++ x :: post ∧
      (∀ y ∈ pre, attempt (p.route s.dst) l b s.value s.payFees y = none) ∧
      attempt (p.route s.dst) l b s.value s.payFees x = some e ∧
      (s.size = ⟨x.cells, x.bits⟩ → x.cells ≤ l.cells → x.bits ≤ l.bits → x.depth ≤ l.depth →
       (∀ fine, e ≠ .refused .tooMuch fine) →
       e.outcome self b.balance s = send p self b.balance s) ∧
      (l.cells < x.cells ∨ l.bits < x.bits ∨ l.depth < x.depth →
        ∃ fine, e = .refused .tooBig fine) := by
  obtain ⟨_, pre, x, post, eq, earlier, atX⟩ := (selection _ v xs e next code).mp h
  refine ⟨pre, x, post, eq, earlier, atX, ?_, ?_⟩
  · intro size hc hb hd within
    exact attempt_is_send p self l b s x e size hc hb hd atX within
  · intro above
    obtain ⟨amount, hf⟩ := size_comes_first (p.route s.dst) l b s.value s.payFees x above
    exact ⟨amount, Option.some.inj (atX.symm.trans hf)⟩

/-- Neither a skipped nor a reported refusal emits a message. Both deduct
    the same single fine and preserve all earlier fees and size counters. -/
theorem refusal {A : Type} (self : A) (s : Send A) (i : Input) (v : Valid i)
    (xs : List Layout) (why : Why) (fine : Nat) (b : Book) (code : Nat)
    (h : run i xs = some (.refused why fine, b, code)) :
    ((End.refused why fine).outcome self i.b.balance s).2.2.2 = none ∧
    b = { i.b with balance := i.b.balance - fine, fines := i.b.fines + fine,
                   skipped := i.b.skipped + i.ignore.toNat } ∧
    code = (if i.ignore then 1 else why.code) := by
  have pub := ((selection _ v _ _ _ _).mp h).1
  have state : (i.b.finish i.ignore (.refused why fine)).1 = b :=
    congrArg (fun z => z.2.1) pub
  have result : Transfer.Printed.Result.number (i.b.finish i.ignore (.refused why fine)).2 = code :=
    congrArg (fun z => z.2.2) pub
  rw [← state, ← result]
  cases hi : i.ignore <;> simp [Book.finish, Transfer.Printed.Result.number, End.outcome]

private def exampleInput : Input :=
  ⟨⟨0, 0, 262144, 32768⟩, ⟨8, 64, 4, 3, 64⟩, ⟨100, 0, 0, 0, 0, 0, 0, 0⟩,
   12, false, false, 8⟩

private def unpacked : Layout := ⟨1, 1, 1, none⟩
private def packed : Layout := ⟨1, 1, 1, some 5⟩

theorem witnesses :
    Valid exampleInput ∧ Valid {exampleInput with ignore := true} ∧
    Valid {exampleInput with value := 1, read := 1} ∧
    run exampleInput [unpacked, unpacked] = none ∧
    run exampleInput [unpacked, packed, ⟨9, 1, 1, none⟩] =
      some (.sent 12 8 2 2 1 2 6, ⟨88, 0, 2, 4, 1, 2, 6, 0⟩, 0) ∧
    run exampleInput [unpacked, ⟨1, 1, 1, some 64⟩, packed] =
      some (.refused .tooMuch 1, ⟨99, 1, 0, 0, 0, 0, 0, 0⟩, 47) ∧
    run exampleInput [⟨9, 1, 1, none⟩, packed] =
      some (.refused .tooBig 8, ⟨92, 8, 0, 0, 0, 0, 0, 0⟩, 40) ∧
    run {exampleInput with ignore := true} [⟨9, 1, 1, none⟩, packed] =
      some (.refused .tooBig 8, ⟨92, 8, 0, 0, 0, 0, 0, 1⟩, 1) ∧
    run {exampleInput with value := 1, read := 1} [unpacked, packed] =
      some (.refused .unpaid 1, ⟨99, 1, 0, 0, 0, 0, 0, 0⟩, 37) := by
  simp only [valid_iff]
  decide

end Layouts
#print axioms Layouts.single
#print axioms Layouts.whole
#print axioms Layouts.selection
#print axioms Layouts.exhausted
#print axioms Layouts.conservation
#print axioms Layouts.valid_iff
#print axioms Layouts.retry
#print axioms Layouts.stop
#print axioms Layouts.projection
#print axioms Layouts.refusal
#print axioms Layouts.witnesses
