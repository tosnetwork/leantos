import Acceptance
namespace RelayWire
abbrev Words := List Nat
abbrev Catalog := List Words
abbrev Reply := Bool × List Words
def arity (i : Nat) := [4,3,5,4,8,8,5][i/2]?.getD 0
def width (i : Nat) := if i/2 = 4 then 8 else 1
def body (id : Nat) :=
  let k := id/2
  let alt := id%2 = 1
  if k = 0 ∨ k = 2 then (if k = 0 ∧ alt then 9100 else 3300)
  else if k = 1 then (if alt then 23160 else 23063)
  else if k = 3 then 500 + 1067 * 3 + 24 * 100
  else if k = 6 then 3700 else 2800
theorem metadata : ∀ i : Fin 14,
    body i = Machine.VMExtensions.price (i.val/2) (i.val%2) ∧
    width i = (if i.val/2 = 4 then 8 else 1) ∧
    arity i = [4,3,5,4,8,8,5][i.val/2]?.getD 0 := by decide
def args (i : Nat) := List.replicate (arity i) (i+16)
def outs (i : Nat) := List.replicate (width i) i
def tokenOK (w : Nat) := decide ((0 < w ∧ w ≤ 20000) ∨ (65536 < w ∧ w ≤ 65744))
def cold (xs : Words) := (xs.map (fun w => if w < 65536 then w else 100)).sum
def accepts (id : Nat) (p : Words) :=
  decide (0 < p.length ∧ p.length ≤ 91) && p.all tokenOK &&
  decide (cold p = Machine.VMExtensions.price (id/2) (id%2))
def read : Nat → Nat → Words → Option (Catalog × Words)
  | 0, _, xs => some ([],xs)
  | n+1, id, tag::len::xs =>
    let p := xs.take len
    if tag = id ∧ p.length = len ∧ accepts id p then
      (read n (id+1) (xs.drop len)).map fun (ps,tail) => (p::ps,tail)
    else none
  | _+1, _, _ => none

def frames : Nat → Catalog → Words
  | _, [] => []
  | id, p::ps => id :: p.length :: (p ++ frames (id+1) ps)
def valid : Nat → Catalog → Bool
  | _, [] => true
  | id, p::ps => accepts id p && valid (id+1) ps

theorem parse (ps : Catalog) (id : Nat) (tail : Words) :
    read ps.length id (frames id ps ++ tail) =
      if valid id ps then some (ps,tail) else none := by
  induction ps generalizing id with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.length_cons,frames,List.cons_append,List.append_assoc,read,List.take_left,
      List.drop_left,valid,ih]
    by_cases h : accepts id p = true <;> by_cases t : valid (id+1) ps = true <;> simp [h,t]

theorem tokenDomain (x : Nat) :
    tokenOK x = true ↔ (0 < x ∧ x ≤ 20000) ∨ (65536 < x ∧ x ≤ 65744) := by
  simp [tokenOK]

theorem lengths (id : Nat) (p : Words) :
    accepts id p = true ↔ (0 < p.length ∧ p.length ≤ 91) ∧ p.all tokenOK ∧
      cold p = Machine.VMExtensions.price (id/2) (id%2) := by
  simp [accepts,and_assoc]

def call (i j g : Nat) (a b : Words) :=
  Bridge.run g a b (args i) (args j) (outs i) (outs j) (args i ++ (args j ++ [41,42]))

def render (key i j g : Nat) (a b : Words) :=
  let r := call i j g a b
  [key,r.1.1,r.1.2.1,r.1.2.2,r.2.1,r.2.2.1] ++ r.2.2.2.getD []

theorem dims (i : Nat) (h : i < 14) :
    (1 ≤ (outs i).length ∧ (outs i).length ≤ 16) ∧
    (1 ≤ (args i).length ∧ (args i).length ≤ 16) := by
  have u : ∀ i : Fin 14, (1 ≤ width i ∧ width i ≤ 16) ∧
      (1 ≤ arity i ∧ arity i ≤ 16) := by decide
  simpa [outs,args] using u ⟨i,h⟩

theorem shape (key i j g : Nat) (hi : i < 14) (hj : j < 14) (a b : Words) :
    let z := Bridge.observe g Bridge.blank a b
    render key i j g a b =
      [key,z.1.1,z.1.2.1,z.1.2.2,Bridge.pack (width i) (arity j),z.2.1] ++
      (outs j ++ (outs i ++ [41,42])) := by
  unfold render call Bridge.run
  simp only [Bridge.compose _ _ _ _ _ (dims i hi).1 (dims j hj).2,Option.getD_some]
  simp [outs,args]

theorem gas (i j g : Nat) (hi : i < 14) (hj : j < 14)
    (p q : Pair.Plan) (vp : Bridge.valid p) (vq : Bridge.valid q) :
    let z := call i j g (p.map Bridge.token) (q.map Bridge.token)
    (z.1 = (0,Acceptance.actual (Pair.walk [] p) (Pair.walk p q),4) ↔
      99 + (Pair.charges [] p).sum + (Pair.charges [] q).sum ≤ g + 75*z.2.2.1) ∧
    (g ≤ 100000 → z.1.2.1 ≤ 120000) ∧
    z.2.2.2 = some (outs j ++ (outs i ++ [41,42])) :=
  Acceptance.general _ _ _ _ _ _ _ _ vp vq (dims i hi).1 (dims j hj).2

structure Q where
  key : Nat
  i : Nat
  j : Nat
  g : Nat
def enc (q : Q) := [q.key,q.i,q.j,q.g]
def legal (q : Q) := decide (q.key < 2^32 ∧ q.i < 14 ∧ q.j < 14 ∧ q.g ≤ 100000)
def out (ps : Catalog) (q : Q) := render q.key q.i q.j q.g (ps[q.i]?.getD []) (ps[q.j]?.getD [])
def run (ps : Catalog) : Nat → Words → Reply
  | 0, xs => (xs.isEmpty,[])
  | n+1, key::i::j::gas::xs =>
    if key < 2^32 ∧ i < 14 ∧ j < 14 ∧ gas ≤ 100000 then
      let r := run ps n xs
      (r.1,out ps ⟨key,i,j,gas⟩ :: r.2)
    else (false,[])
  | _+1, _ => (false,[])

def drive (words : Words) : Reply :=
  match read 14 0 words with
  | some (ps,n::xs) => if 0 < n ∧ n ≤ 256 then run ps n xs else (false,[])
  | _ => (false,[])

theorem single (ps : Catalog) (q : Q) (n : Nat) (xs : Words) :
    run ps (n+1) (enc q ++ xs) = if legal q then
      ((run ps n xs).1,out ps q :: (run ps n xs).2) else (false,[]) := by
  simp [enc,run,legal]

theorem segment (ps : Catalog) (qs : List Q) (h : qs.all legal)
    (n : Nat) (tail : Words) :
    run ps (n + qs.length) (qs.flatMap enc ++ tail) =
    ((run ps n tail).1,qs.map (out ps) ++ (run ps n tail).2) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [List.length_cons,← Nat.add_assoc,List.flatMap_cons,List.append_assoc,single,
        ite_eq_left h.1,ih h.2]
    simp

theorem start (ps : Catalog) (h : ps.length = 14) (v : valid 0 ps) (n : Nat) (xs : Words) :
    drive (frames 0 ps ++ n::xs) =
      if 0 < n ∧ n ≤ 256 then run ps n xs else (false,[]) := by
  have a := parse ps 0 (n::xs)
  rw [h,ite_eq_left v] at a
  simp [drive,a]

theorem complete (ps : Catalog) (h : ps.length = 14) (v : valid 0 ps)
    (qs : List Q) (ok : qs.all legal) (size : 0 < qs.length ∧ qs.length ≤ 256)
    (tail : Words) :
    drive (frames 0 ps ++ qs.length::(qs.flatMap enc ++ tail)) =
      (tail.isEmpty, qs.map (out ps)) := by
  have r := segment ps qs ok 0 tail
  rw [Nat.zero_add] at r
  rw [start ps h v,ite_eq_left size,r]
  simp [run]

theorem badHeader (ps : Catalog) (h : ps.length = 14) (v : valid 0 ps = false)
    (xs : Words) : drive (frames 0 ps ++ xs) = (false,[]) := by
  have a := parse ps 0 xs
  rw [h,ite_eq_right (by simp [v])] at a
  simp [drive,a]

theorem short (ps : Catalog) (n : Nat) (tail : Words) (h : tail.length < 4) :
    run ps (n+1) tail = (false,[]) := by
  match tail with
  | [] | [_] | [_,_] | [_,_,_] => rfl
  | _::_::_::_::_ => simp at h;omega

def decode (w : Nat) : Int :=
  if 65536 < w then -((w-65536 : Nat) : Int) else (w : Int)

theorem liftToken (x : Nat) (h : tokenOK x) :
    -208 ≤ decode x ∧ decode x ≤ 20000 ∧ decode x ≠ 0 ∧
    Bridge.token (decode x) = x ∧ Pair.fee [] (decode x) =
      (if x < 65536 then x else 100) := by
  rw [tokenDomain] at h
  simp [Bridge.token,Pair.fee,Pair.hit]
  unfold decode
  split <;> split <;> split <;> omega

theorem liftPlan (id : Nat) (p : Words) (h : accepts id p) :
    Bridge.valid (p.map decode) ∧ (p.map decode).map Bridge.token = p ∧
    (Pair.charges [] (p.map decode)).sum = Machine.VMExtensions.price (id/2) (id%2) := by
  rw [lengths] at h
  have a := List.all_eq_true.mp h.2.1
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    have k := liftToken w (a w hw)
    exact ⟨k.1,k.2.1,k.2.2.1⟩
  · rw [List.map_map]
    exact List.map_congr_left (fun w hw => (liftToken w (a w hw)).2.2.2.1) |>.trans (List.map_id p)
  · rw [← h.2.2,Pair.charges,List.map_map,cold]
    exact congrArg List.sum (List.map_congr_left fun w hw => (liftToken w (a w hw)).2.2.2.2)

theorem tariff (i j g : Nat) (hi : i < 14) (hj : j < 14)
    (a b : Words) (va : accepts i a) (vb : accepts j b) :
    let z := call i j g a b
    (z.1 = (0,Acceptance.actual (Pair.walk [] (a.map decode))
       (Pair.walk (a.map decode) (b.map decode)),4) ↔
      99 + Machine.VMExtensions.price (i/2) (i%2) +
      Machine.VMExtensions.price (j/2) (j%2) ≤ g + 75*z.2.2.1) ∧
    (g ≤ 100000 → z.1.2.1 ≤ 120000) ∧
    z.2.2.2 = some (outs j ++ (outs i ++ [41,42])) := by
  obtain ⟨a1,a2,a3⟩ := liftPlan i a va
  obtain ⟨b1,b2,b3⟩ := liftPlan j b vb
  simpa only [a2,b2,a3,b3] using gas i j g hi hj _ _ a1 b1

theorem stopAfter (ps : Catalog) (qs : List Q) (ok : qs.all legal)
    (n : Nat) (tail : Words) (fail : run ps n tail = (false,[])) :
    run ps (n+qs.length) (qs.flatMap enc ++ tail) = (false,qs.map (out ps)) := by
  rw [segment ps qs ok,fail]
  simp

theorem lookup (ps : Catalog) (id n : Nat) (h : valid id ps) (lt : n < ps.length) :
    accepts (id+n) (ps[n]?.getD []) = true := by
  induction ps generalizing id n with
  | nil => simp at lt
  | cons p ps ih =>
    rw [valid,Bool.and_eq_true] at h
    cases n with
    | zero => simpa using h.1
    | succ n =>
      have t := ih (id+1) n h.2 (by simpa using lt)
      simpa [show id+n.succ = id+1+n by omega] using t

theorem fromCatalog (ps : Catalog) (h : ps.length = 14) (v : valid 0 ps)
    (q : Q) (ok : legal q) :
    let a := ps[q.i]?.getD []
    let b := ps[q.j]?.getD []
    let z := call q.i q.j q.g a b
    out ps q = [q.key,z.1.1,z.1.2.1,z.1.2.2,Bridge.pack (width q.i) (arity q.j),z.2.2.1] ++
      (outs q.j ++ (outs q.i ++ [41,42])) ∧
    z.1.2.1 ≤ 120000 ∧
    (z.1 = (0, Acceptance.actual (Pair.walk [] (a.map decode))
      (Pair.walk (a.map decode) (b.map decode)),4) ↔
      99 + Machine.VMExtensions.price (q.i/2) (q.i%2) +
      Machine.VMExtensions.price (q.j/2) (q.j%2) ≤ q.g + 75*z.2.2.1) := by
  rw [legal,decide_eq_true_eq] at ok
  obtain ⟨_,hi,hj,hg⟩ := ok
  have x := lookup ps 0 q.i v (by omega)
  have y := lookup ps 0 q.j v (by omega)
  rw [Nat.zero_add] at x y
  have t := tariff _ _ q.g hi hj _ _ x y
  exact ⟨shape _ _ _ _ hi hj _ _,t.2.1 hg,t.1⟩

theorem badTag (n id tag len : Nat) (xs : Words) (h : tag ≠ id) :
    read (n+1) id (tag::len::xs) = none := by simp [read,h]

theorem shortFrame (n id len : Nat) (xs : Words) (h : xs.length < len) :
    read (n+1) id (id::len::xs) = none := by
  simp [read, Nat.min_eq_right (Nat.le_of_lt h), Nat.ne_of_lt h]
end RelayWire


namespace RelayWire

theorem parsed (xs : Words) (n id : Nat) (ps : Catalog) (tail : Words)
    (h : read n id xs = some (ps,tail)) :
    ps.length = n ∧ valid id ps ∧ xs = frames id ps ++ tail := by
  induction n generalizing id xs ps with
  | zero =>
    simp [read] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    match xs with
    | [] | [_] => simp [read] at h
    | tag::len::xs =>
      simp only [read] at h
      split at h
      · rename_i c
        rcases c with ⟨rfl,he,ok⟩
        cases er : read n (tag+1) (xs.drop len) with
        | none => simp [er] at h
        | some pair =>
          obtain ⟨qs,rest⟩ := pair
          simp [er] at h
          rcases h with ⟨rfl,rfl⟩
          obtain ⟨a,b,t⟩ := ih _ _ _ er
          simp [valid,ok,b,frames,a,he,← t]
      · contradiction

theorem headerIff (xs : Words) (n id : Nat) (ps : Catalog) (tail : Words) :
    read n id xs = some (ps,tail) ↔
    ps.length = n ∧ valid id ps ∧ xs = frames id ps ++ tail := by
  constructor
  · exact parsed xs n id ps tail
  · rintro ⟨rfl,h,rfl⟩
    rw [parse,ite_eq_left h]


theorem accepted (ps : Catalog) (n : Nat) (xs : Words) (rows : List Words)
    (h : run ps n xs = (true,rows)) :
    ∃ qs : List Q, qs.length = n ∧ qs.all legal ∧
      xs = qs.flatMap enc ∧ rows = qs.map (out ps) := by
  induction n generalizing xs rows with
  | zero =>
    cases xs with
    | nil => exact ⟨[],rfl,rfl,rfl, (congrArg Prod.snd h).symm⟩
    | cons => simp [run] at h
  | succ n ih =>
    match xs with
    | [] | [_] | [_,_] | [_,_,_] => simp [run] at h
    | key::i::j::g::xs =>
      let q : Q := ⟨key,i,j,g⟩
      change run ps (n+1) (enc q ++ xs) = _ at h
      rw [single] at h
      split at h
      · rename_i ok
        have r : run ps n xs = (true,(run ps n xs).2) := by
          have e := congrArg Prod.fst h
          exact Prod.ext e rfl
        obtain ⟨qs,a,b,t,u⟩ := ih _ _ r
        refine ⟨q::qs,by simp [a],by simp [ok,b],?_,?_⟩
        · simp [q,enc,t]
        · exact (congrArg Prod.snd h).symm.trans (congrArg (out ps q :: ·) u)
      · simp at h

theorem exact (xs : Words) (rows : List Words) :
    drive xs = (true,rows) ↔
    ∃ (ps : Catalog) (qs : List Q), ps.length = 14 ∧ valid 0 ps ∧
      (0 < qs.length ∧ qs.length ≤ 256) ∧ qs.all legal ∧
      xs = frames 0 ps ++ qs.length :: qs.flatMap enc ∧ rows = qs.map (out ps) := by
  constructor
  · intro h
    unfold drive at h
    split at h
    · rename_i ps n ys eq
      split at h
      · rename_i size
        obtain ⟨a,b,t⟩ := parsed _ _ _ _ _ eq
        obtain ⟨qs,rfl,u,rfl,r⟩ := accepted _ _ _ _ h
        exact ⟨ps,qs,a,b,size,u,t,r⟩
      · simp at h
    · simp at h
  · rintro ⟨ps,qs,a,b,c,d,rfl,rfl⟩
    simpa using complete ps a b qs d c []

end RelayWire
#guard RelayWire.tokenOK 65536 == false
#guard RelayWire.tokenOK 65744 == true
#guard RelayWire.run [] 0 [1] == (false,[])
