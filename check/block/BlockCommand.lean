import Block
namespace Lower
open Block
def chain (before prior lt expected last time : Nat) : Nat :=
  if before != expected || prior != last || lt <= time then 0 else 1
def charge (total fee : Nat) := (total + fee) % 2^128
def commit (ok : Bool) (old post fees : Nat) : Nat × Nat :=
  if ok then (post,fees) else (old,0)

structure Seen where
  key : Nat
  state : Nat
  prev : Nat
  time : Nat

def entry (t : Tx) : Seen := ⟨t.account,t.after,t.hash,t.lt⟩

def visit (t : Tx) (v : Bool) (e : Seen) :=
  if t.account = e.key then chain t.before t.prior t.lt e.state e.prev e.time == 1 else v

def book (h : List Tx) (k : Nat) : Option Tx :=
  h.foldl (fun a t => if k=t.account then some t else a) none

theorem chainEq (t p : Tx) :
    (chain t.before t.prior t.lt p.after p.hash p.lt == 1) = linked t (some p) := by
  simp [chain,linked]
  grind

theorem chargeEq (a b : Nat) (x : a < 2^120) (y : b < 2^120) :
    charge a b = a+b ∧ a+b < 2^128 := by
  have h : a+b < 2^128 := by omega
  exact ⟨Nat.mod_eq_of_lt h,h⟩

theorem commitEq (s : State) (old post : Nat) :
    commit (s.code == 0) old post s.fees =
      ((publish old post s).1,(publish old post s).2.1) := by
  simp [commit,publish]
  split <;> simp

theorem pushed (h : List Tx) (p : Tx) (k : Nat) :
    book (h++[p]) k = if k=p.account then some p else book h k := by
  simp [book]

theorem scan (h : List Tx) (t : Tx) :
    (h.map entry).foldl (visit t) true = linked t (book h t.account) := by
  rw [← List.reverse_reverse h]
  generalize h.reverse = ys
  induction ys with
  | nil => rfl
  | cons p h ih =>
    rw [List.reverse_cons]
    rw [pushed,List.map_append,List.foldl_append,ih]
    simp [visit,entry,chainEq]
    split <;> rfl

structure Log where
  code : Nat
  history : List Seen
  fees : Nat
  received : Nat
  sent : Nat

def runOne (l : Log) (t : Tx) : Option Log :=
  let valid := l.history.foldl (visit t) true
  let code := if l.code = 0 ∧ !valid then 8 else l.code
  if code = 0 then
    if l.fees ≥ 2^120 then none else
    some ⟨code,l.history++[entry t],charge l.fees t.fee,
      l.received+(if t.input ≠ 0 then 1 else 0),l.sent+t.outputs.length⟩
  else some {l with code}

def Rel (l : Log) (s : State) := l.code = s.code ∧ l.fees = s.fees ∧
  l.received = s.received ∧ l.sent = s.sent.length ∧
  ∃ h, l.history = h.map entry ∧ s.last = book h

theorem one {l : Log} {s : State} (t : Tx) (rel : Rel l s)
    (room : s.fees < 2^120) (fee : t.fee < 2^64) :
    ∃ u, runOne l t = some u ∧ Rel u (step s t) := by
  obtain ⟨a,b,c,d,h,e,f⟩ := rel
  by_cases live : s.code = 0
  · cases ok : linked t (book h t.account) with
    | false =>
      simp [runOne,step,a,live,f,e,scan,ok,Rel,b,c,d]
      exact ⟨h,rfl,rfl⟩
    | true =>
      have add := (chargeEq _ _ room (show t.fee < 2^120 by omega)).1
      simp [runOne,step,a,live,f,e,scan,ok,Rel,b,c,d,Nat.not_le.mpr room,add]
      refine ⟨h++[t],by simp,?_⟩
      funext k;rw [pushed]
  · simp [runOne,step,a,live,Rel,b,c,d]
    exact ⟨h,e,f⟩

def init (code : Nat) : Log := ⟨code,[],0,0,0⟩
def done (l : Log) (old post : Nat) : List Nat :=
  let result := commit (l.code == 0) old post l.fees
  [l.code,result.1,result.2,if l.code ≠ 0 then 0 else l.received,
    if l.code ≠ 0 then 0 else l.sent]

def expected (s : State) (old post : Nat) : List Nat :=
  let res := publish old post s
  [s.code,res.1,res.2.1,res.2.2.1,res.2.2.2.length]

theorem finalEq {l s} (r : Rel l s) (old post : Nat) :
    done l old post = expected s old post := by
  obtain ⟨a,b,c,d,_⟩ := r
  by_cases ok : s.code = 0 <;> simp [done,commit,expected,publish,a,b,c,d,ok]

theorem feeBound (s : State) (t : Tx) : (step s t).fees ≤ s.fees+t.fee := by
  unfold step
  split
  · exact Nat.le_add_right _ _
  split <;> simp

def replay : List Tx → Log → Option Log
  | [], l => some l
  | t::ts,l => (runOne l t).bind (replay ts)

theorem many (ts : List Tx) {l s} (r : Rel l s)
    (small : s.fees+(ts.map Tx.fee).sum < 2^120)
    (width : ∀ t ∈ ts, t.fee < 2^64) :
    ∃ out, replay ts l = some out ∧ Rel out (ts.foldl step s) := by
  induction ts generalizing s l with
  | nil => exact ⟨l,rfl,r⟩
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons] at small
    obtain ⟨u,h,rel⟩ := one t r (by omega) (width t (by simp))
    have b := feeBound s t
    rw [replay,h,Option.bind_some,List.foldl_cons]
    exact ih rel (by omega) (fun a m => width a (by simp [m]))

theorem all (ts : List Tx) (code old post : Nat)
    (small : (ts.map Tx.fee).sum < 2^120)
    (width : ∀ t ∈ ts, t.fee < 2^64) :
    (replay ts (init code)).map (fun l => done l old post) =
      some (expected (ts.foldl step (empty code)) old post) := by
  have r : Rel (init code) (empty code) := ⟨rfl,rfl,rfl,rfl,[],rfl,rfl⟩
  obtain ⟨l,h,p⟩ := many ts r (by simpa [empty]) width
  rw [h,Option.map_some,finalEq p]

theorem rejects {l : Log} (t : Tx) (live : l.code = 0)
    (valid : l.history.foldl (visit t) true = true) (limit : 2^120 ≤ l.fees) :
    runOne l t = none := by simp [runOne,live,valid,limit]

#print axioms chainEq
#print axioms chargeEq
#print axioms commitEq
#print axioms pushed
#print axioms scan
#print axioms one
#print axioms finalEq
#print axioms feeBound
#print axioms many
#print axioms all
#print axioms rejects
end Lower

open Block Lower
namespace Wire

abbrev Words := List Nat
abbrev Lines := List Words
abbrev Result := Bool × Lines

def fixed (t : Tx) (n : Nat) : Words :=
  [t.account,t.before,t.after,t.prior,t.hash,t.lt,t.fee,t.aborted,t.exit,t.bounce,t.input,n]

def encode (t : Tx) := fixed t t.outputs.length ++ t.outputs

def parse : Words → Option (Tx × Nat × Words)
  | a::b::c::p::h::lt::fee::ab::ex::bo::input::n::ys =>
    some (⟨a,b,c,p,h,lt,fee,ab,ex,bo,input,ys.take n⟩,n,ys.drop n)
  | _ => none

theorem exactFrame (t : Tx) (tail : Words) :
    parse (encode t ++ tail) = some (t,t.outputs.length,tail) := by
  simp [encode,fixed,parse]

theorem partialFrame (t : Tx) (n : Nat) (h : t.outputs.length < n) :
    parse (fixed t n ++ t.outputs) = some (t,n,[]) := by
  simp [fixed,parse,List.take_of_length_le (Nat.le_of_lt h),List.drop_eq_nil_of_le (Nat.le_of_lt h)]

theorem short (xs : Words) (h : xs.length < 12) : parse xs = none := by
  unfold parse
  split
  · simp at h; omega
  · rfl

def rows (i : Nat) (t : Tx) (code fees sent n : Nat) : Lines :=
  [i,code,t.hash,t.after,fees,t.aborted,t.exit,t.bounce,t.input,n,sent] ::
    (t.outputs.zipIdx.map fun x => [i,x.2,x.1])

def lastLine (l : Log) (old post : Nat) :=
  let result := commit (l.code == 0) old post l.fees
  [l.code,result.1,result.2,if l.code ≠ 0 then 0 else l.received,if l.code ≠ 0 then 0 else l.sent]

def output (i : Nat) (t : Tx) (code fees sent n : Nat) : Lines :=
  [i,code,t.hash,t.after,fees,t.aborted,t.exit,t.bounce,t.input,n,sent] ::
    (t.outputs.zipIdx.map fun x => [i,x.2,x.1])

def prepend (ls : Lines) (r : Result) : Result := (r.1,ls ++ r.2)

-- The driver adds the advertised size and prints the first line before
-- pulling any of the output IDs. For a short final record, restore that
-- missing count without allocating an array of the declared length.
def header (i : Nat) (t : Tx) (u : Log) (n : Nat) : Lines :=
  rows i t u.code u.fees (u.sent + if u.code = 0 then n-t.outputs.length else 0) n

def body (old post : Nat) : Nat → Nat → Log → Words → Result
  | 0,_,l,_ => (true,[lastLine l old post])
  | m+1,i,l,xs =>
    match parse xs with
    | none => (false,[])
    | some (t,n,ys) =>
      match runOne l t with
      | none => (false,[])
      | some u =>
        prepend (header i t u n) (if t.outputs.length < n then (false,[])
          else body old post m (i+1) u ys)

def drive : Words → Result
  | old::post::code::n::rest => body old post n 0 (init code) rest
  | _ => (false,[])

def spec (old post : Nat) : List Tx → Nat → State → Lines
  | [],_,s => [expected s old post]
  | t::ts,i,s =>
    let z := step s t
    output i t z.code z.fees z.sent.length t.outputs.length ++ spec old post ts (i+1) z

theorem rowEq : rows = output := by rfl
theorem lastEq : lastLine = done := by rfl
#print axioms rowEq
#print axioms lastEq

theorem cut (old post m i : Nat) (l u : Log) (t : Tx) (n : Nat)
    (h : t.outputs.length < n) (a : runOne l t = some u) :
    body old post (m+1) i l (fixed t n ++ t.outputs) =
      (false,header i t u n) := by simp [body,partialFrame t n h,a,prepend,h]

theorem frame (old post m i : Nat) (l u : Log) (t : Tx) (tail : Words)
    (a : runOne l t = some u) :
    body old post (m+1) i l (encode t ++ tail) =
      prepend (output i t u.code u.fees u.sent t.outputs.length)
        (body old post m (i+1) u tail) := by
  simp [body,exactFrame,a,header,rowEq]

theorem many (old post : Nat) (ts : List Tx) (i : Nat) (l : Log) (s : State)
    (tail : Words) (r : Rel l s)
    (small : s.fees+(ts.map Tx.fee).sum < 2^120)
    (width : ∀ t ∈ ts, t.fee < 2^64) :
    body old post ts.length i l (ts.flatMap encode ++ tail) =
      (true,spec old post ts i s) := by
  induction ts generalizing i l s with
  | nil => simp [body,spec,lastEq,finalEq r]
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons] at small
    obtain ⟨u,h,rel⟩ := one t r (by omega) (width t (by simp))
    have b := feeBound s t
    have next := ih (i+1) u (step s t) rel (by omega) (fun a m => width a (by simp [m]))
    rw [List.length_cons,List.flatMap_cons,List.append_assoc,frame _ _ _ _ _ _ _ _ h,next]
    simp [prepend,spec,rel.1,rel.2.1,rel.2.2.2.1]

theorem complete (ts : List Tx) (code old post : Nat) (tail : Words)
    (small : (ts.map Tx.fee).sum < 2^120)
    (width : ∀ t ∈ ts, t.fee < 2^64) :
    drive (old::post::code::ts.length::(ts.flatMap encode ++ tail)) =
      (true,spec old post ts 0 (empty code)) := by
  have r : Rel (init code) (empty code) := ⟨rfl,rfl,rfl,rfl,[],rfl,rfl⟩
  exact many old post ts 0 _ _ tail r (by simpa [empty]) width

#print axioms exactFrame
#print axioms partialFrame
#print axioms short
#print axioms cut
#print axioms frame
#print axioms many
#print axioms complete
end Wire

namespace Wire
def traceRows : List Tx → Nat → State → Lines
  | [],_,_ => []
  | t::ts,i,s =>
    let z := step s t
    output i t z.code z.fees z.sent.length t.outputs.length ++ traceRows ts (i+1) z

theorem kept (old post n : Nat) (ts : List Tx) (i : Nat) (l : Log) (s : State)
    (tail : Words) (r : Rel l s)
    (small : s.fees+(ts.map Tx.fee).sum < 2^120)
    (width : ∀ t ∈ ts, t.fee < 2^64) :
    ∃ u, Rel u (ts.foldl step s) ∧
    body old post (ts.length+n) i l (ts.flatMap encode ++ tail) =
      prepend (traceRows ts i s) (body old post n (i+ts.length) u tail) := by
  induction ts generalizing i l s with
  | nil => exact ⟨l,r,by simp [traceRows,prepend]⟩
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons] at small
    obtain ⟨u,h,rel⟩ := one t r (by omega) (width t (by simp))
    have b := feeBound s t
    obtain ⟨v,rv,eq⟩ := ih (i+1) u (step s t) rel (by omega) (fun a m => width a (by simp [m]))
    refine ⟨v,rv,?_⟩
    rw [List.length_cons,Nat.succ_add,List.flatMap_cons,List.append_assoc,frame _ _ _ _ _ _ _ _ h,eq]
    simp [traceRows,rel.1,rel.2.1,rel.2.2.2.1,prepend,List.append_assoc,
      show i+1+ts.length = i+(ts.length+1) by omega]

theorem shortAfter (old post code n : Nat) (ts : List Tx)
    (tail : Words) (few : tail.length < 12)
    (small : (ts.map Tx.fee).sum < 2^120)
    (width : ∀ t ∈ ts, t.fee < 2^64) :
    drive (old::post::code::(ts.length+(n+1))::(ts.flatMap encode ++ tail)) =
      (false,traceRows ts 0 (empty code)) := by
  have r : Rel (init code) (empty code) := ⟨rfl,rfl,rfl,rfl,[],rfl,rfl⟩
  obtain ⟨u,_,eq⟩ := kept old post (n+1) ts 0 _ _ tail r (by simpa [empty]) width
  rw [drive,eq]
  simp [body,short tail few,prepend]

theorem noHeader (xs : Words) (h : xs.length < 4) : drive xs = (false,[]) := by
  unfold drive
  split
  · simp at h; omega
  · rfl

#print axioms kept
#print axioms shortAfter
#print axioms noHeader
end Wire

namespace Wire
theorem shortPayloadAfter (old post code n : Nat) (ts : List Tx) (t : Tx)
    (size : Nat) (few : t.outputs.length < size)
    (small : (ts.map Tx.fee).sum + t.fee < 2^120)
    (width : ∀ a ∈ ts, a.fee < 2^64) (fee : t.fee < 2^64) :
    ∃ u, Rel u (step (ts.foldl step (empty code)) t) ∧
      drive (old::post::code::(ts.length+(n+1))::(ts.flatMap encode ++ (fixed t size ++ t.outputs))) =
        (false,traceRows ts 0 (empty code) ++ header ts.length t u size) := by
  have r : Rel (init code) (empty code) := ⟨rfl,rfl,rfl,rfl,[],rfl,rfl⟩
  have bound (s : State) (xs : List Tx) :
      (xs.foldl step s).fees ≤ s.fees + (xs.map Tx.fee).sum := by
    induction xs generalizing s with
    | nil => simp
    | cons a xs ih =>
      have b := feeBound s a
      have j := ih (step s a)
      simp only [List.foldl_cons,List.map_cons,List.sum_cons]
      omega
  have b := bound (empty code) ts
  change (ts.foldl step (empty code)).fees ≤ 0 + (ts.map Tx.fee).sum at b
  obtain ⟨l,rel,eq⟩ := kept old post (n+1) ts 0 _ _ (fixed t size ++ t.outputs) r
    (by simp [empty];omega) width
  obtain ⟨u,h,p⟩ := one t rel (by omega) fee
  refine ⟨u,p,?_⟩
  rw [drive,eq,cut _ _ _ _ _ _ _ _ few h]
  simp [prepend]

#print axioms shortPayloadAfter
end Wire

namespace BlockCommand
open Block Wire

-- Decimal output follows ReplayText. The command also accepts a leading
-- plus and zero padding on input.
abbrev Bytes := List Nat
abbrev Args := List Bytes

-- The wire alphabet is ASCII. No whitespace is part of an argument.
def decimal (n : Nat) : Bytes :=
  if n < 10 then [48+n] else decimal (n/10) ++ [48+n%10]
termination_by n
decreasing_by omega

def value (s : Bytes) := s.foldl (fun a b => a*10 + (b-48)) 0

theorem digits (n : Nat) : ∀ c ∈ decimal n, 48 ≤ c ∧ c < 58 := by
  rw [decimal]
  split
  · simp; omega
  · intro c h
    simp only [List.mem_append,List.mem_singleton] at h
    rcases h with h|h
    · exact digits (n/10) c h
    · omega
termination_by n
decreasing_by omega

theorem readBack (n : Nat) : value (decimal n) = n := by
  rw [decimal]
  split
  · simp [value]
  · have h := readBack (n/10)
    unfold value at *
    rw [List.foldl_append,h]
    simp
    omega
termination_by n
decreasing_by omega

def strip : Bytes → Bytes
  | 43::xs => xs
  | xs => xs

def word (s : Bytes) : Option Nat :=
  let ds := strip s
  if ds ≠ [] ∧ (∀ b ∈ ds, 48 ≤ b ∧ b < 58) ∧ value ds < 2^64 then
    some (value ds)
  else none

def spell (plus : Bool) (zeros n : Nat) :=
  (if plus then [43] else []) ++ (List.replicate zeros 48 ++ decimal n)

theorem spelling (p : Bool) (z n : Nat) :
    word (spell p z n) = if n < 2^64 then some n else none := by
  have first : ∃ a as, decimal n = a::as := by
    cases e : decimal n with
    | nil => rw [decimal] at e; split at e <;> simp at e
    | cons a as => exact ⟨a,as,rfl⟩
  obtain ⟨a,as,eq⟩ := first
  have ha := digits n a (by simp [eq])
  have h : strip (spell p z n) = List.replicate z 48 ++ decimal n := by
    cases p
    · cases z
      · simp [spell,eq,strip];split <;> simp_all <;> omega
      · simp [spell,List.replicate_succ,strip]
    · simp [spell,strip]
  have good : ∀ b ∈ List.replicate z 48 ++ decimal n, 48 ≤ b ∧ b < 58 := by
    intro b m
    rcases List.mem_append.mp m with left|right
    · rw [(List.mem_replicate.mp left).2]; decide
    exact digits n b right
  have val : value (List.replicate z 48 ++ decimal n) = n := by
    clear h good
    induction z with
    | zero => exact readBack n
    | succ z ih => simpa [List.replicate_succ,value] using ih
  have ne : List.replicate z 48 ++ decimal n ≠ [] := by simp [eq]
  unfold word; dsimp only; rw [h,val]; simp only [show (_ ≠ []) = True from eq_true ne,eq_true good,true_and]

def scan : Args → Words
  | [] => []
  | s::ss => match word s with
    | none => []
    | some n => n::scan ss

def argv (p : Bool) (z : Nat) (xs : Words) := xs.map (spell p z)

theorem prefixWords (p : Bool) (z : Nat) (xs : Words) (rest : Args)
    (ok : ∀ x ∈ xs, x < 2^64) :
    scan (argv p z xs ++ rest) = xs ++ scan rest := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have fit := ok x (by simp)
    rw [show argv p z (x::xs) = spell p z x :: argv p z xs from rfl,
        List.cons_append,scan,spelling,ite_eq_left fit]
    simp [ih (fun y m => ok y (by simp [m]))]

def line (xs : Words) := [32].intercalate (xs.map decimal) ++ [10]
def stdout (rows : Lines) := rows.flatMap line

def main (args : Args) :=
  let r := drive (scan args)
  (r.1,stdout r.2)

theorem stop (p : Bool) (z : Nat) (xs : Words) (bad : Bytes) (rest : Args)
    (ok : ∀ x ∈ xs, x < 2^64) (failed : word bad = none) :
    main (argv p z xs ++ bad::rest) = ((drive xs).1,stdout (drive xs).2) := by
  simp [main,prefixWords p z xs _ ok,scan,failed]

theorem printed (old post i : Nat) (ts : List Tx) (s : State) :
    spec old post ts i s =
      traceRows ts i s ++ [Lower.expected (ts.foldl step s) old post] := by
  induction ts generalizing i s with
  | nil => rfl
  | cons t ts ih => simp [spec,traceRows,ih]

def command (old post code n : Nat) (ts : List Tx) :=
  old::post::code::n::ts.flatMap encode

theorem feesFit (old post code n : Nat) (ts : List Tx)
    (fit : ∀ x ∈ command old post code n ts, x < 2^64) :
    ∀ t ∈ ts, t.fee < 2^64 := by
  intro t m
  have h : t.fee ∈ ts.flatMap encode := List.mem_flatMap.mpr ⟨t,m,by simp [encode,fixed]⟩
  exact fit _ (by simp [command,h])

theorem complete (p : Bool) (z old post code : Nat) (ts : List Tx) (rest : Args)
    (fit : ∀ x ∈ command old post code ts.length ts, x < 2^64)
    (small : (ts.map Tx.fee).sum < 2^120) :
    main (argv p z (command old post code ts.length ts) ++ rest) =
      (true,stdout (traceRows ts 0 (empty code)) ++
        line (Lower.expected (ts.foldl step (empty code)) old post)) := by
  have width := feesFit _ _ _ _ _ fit
  rw [main,prefixWords _ _ _ _ fit]
  simp only [command,List.cons_append,Wire.complete ts code old post _ small width,printed]
  simp [stdout]

theorem shortRecord (p : Bool) (z old post code n : Nat) (ts : List Tx)
    (tail : Words) (rest : Args) (bad : Bytes) (failed : word bad = none)
    (fit : ∀ x ∈ command old post code (ts.length+(n+1)) ts ++ tail, x < 2^64)
    (few : tail.length < 12) (small : (ts.map Tx.fee).sum < 2^120) :
    main (argv p z (command old post code (ts.length+(n+1)) ts ++ tail) ++ bad::rest) =
      (false,stdout (traceRows ts 0 (empty code))) := by
  have width := feesFit old post code (ts.length+(n+1)) ts
    (fun x m => fit x (List.mem_append_left _ m))
  rw [stop _ _ _ _ _ fit failed]
  simp only [command,List.cons_append,shortAfter old post code n ts tail few small width]

theorem shortOutputs (p : Bool) (z old post code n : Nat) (ts : List Tx)
    (t : Tx) (size : Nat) (rest : Args) (bad : Bytes) (failed : word bad = none)
    (fit : ∀ x ∈ command old post code (ts.length+(n+1)) ts ++ (fixed t size ++ t.outputs), x < 2^64)
    (few : t.outputs.length < size) (small : (ts.map Tx.fee).sum + t.fee < 2^120) :
    ∃ u, Lower.Rel u (step (ts.foldl step (empty code)) t) ∧
      main (argv p z (command old post code (ts.length+(n+1)) ts ++ (fixed t size ++ t.outputs)) ++ bad::rest) =
        (false,stdout (traceRows ts 0 (empty code) ++ header ts.length t u size)) := by
  have width := feesFit old post code (ts.length+(n+1)) ts
    (fun x m => fit x (List.mem_append_left _ m))
  have fee := fit t.fee (List.mem_append_right _ (by simp [fixed]))
  obtain ⟨u,rel,h⟩ := shortPayloadAfter old post code n ts t size few small width fee
  refine ⟨u,rel,?_⟩
  rw [stop _ _ _ _ _ fit failed]
  simp only [command,List.cons_append,h]

#guard word [43,48,48,57] == some 9
#guard word [43,43,57] == none
#guard word [43] == none
#guard word [] == none
#guard word (decimal (2^64)) == none
#guard word (decimal (2^64-1)) == some (2^64-1)
#guard main [[49],[50],[48],[48],[45]] == (true,[48,32,50,32,48,32,48,32,48,10])
#guard main [[49],[50],[49],[48]] == (true,[49,32,49,32,48,32,48,32,48,10])

end BlockCommand
#print axioms BlockCommand.digits
#print axioms BlockCommand.readBack
#print axioms BlockCommand.spelling
#print axioms BlockCommand.prefixWords
#print axioms BlockCommand.stop
#print axioms BlockCommand.printed
#print axioms BlockCommand.feesFit
#print axioms BlockCommand.complete
#print axioms BlockCommand.shortRecord
#print axioms BlockCommand.shortOutputs
