import CellWords
import CellLayouts

namespace CellCommand
open CellFields CellWords CellSelectors
abbrev Raw := List Nat
def Valid (xs : Raw) := ∀ x ∈ xs, x < 256

-- A successful step partitions input into the emitted bytes and untouched remainder.
structure Parser (α : Type) where
  exec : Raw → Option (α × Raw × Raw)
  exactBytes : ∀ bs x out rest, Valid bs → exec bs = some (x,out,rest) → out ++ rest = bs

def give {α : Type} (x : α) : Parser α where
  exec bs := some (x,[],bs)
  exactBytes := by intro bs y out rest _ h; simp at h; simp [←h.2.1,h.2.2]

def link {α β : Type} (p : Parser α) (k : α → Parser β) : Parser β where
  exec bs := do
    let (x,pre,tail) ← p.exec bs
    let (y,post,left) ← (k x).exec tail
    return (y,pre++post,left)
  exactBytes := by
    intro bs y out rest bytes ok
    simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨x,pre,tail⟩,h,⟨z,post,left⟩,t,u⟩ := ok
    have a := p.exactBytes bs x pre tail bytes h
    have good : Valid tail := by
      intro i hi
      apply bytes
      rw [←a]
      exact List.mem_append_right _ hi
    have b := (k x).exactBytes tail z post left good t
    change some (z,pre++post,left) = some (y,out,rest) at u
    simp at u
    rw [←u.2.1,←u.2.2,List.append_assoc,b,a]

instance : Monad Parser where
  pure := give
  bind := link

def stop {α : Type} : Parser α where
  exec _ := none
  exactBytes := by simp

def require (cond : Bool) : Parser Unit := if cond then pure () else stop

def remaining : Parser Nat where
  exec bs := some (bs.length,[],bs)
  exactBytes := by intro bs y out rest _ h; simp at h; simp [←h.2.1,h.2.2]

def chunk (n : Nat) : Parser Raw where
  exec bs := if n ≤ bs.length then some (bs.take n,bs.take n,bs.drop n) else none
  exactBytes := by
    intro bs _ out rest _ ok
    split at ok
    · simp at ok; rw [←ok.2.1,←ok.2.2,List.take_append_drop]
    · contradiction

def number (w : Nat) : Parser Nat where
  exec bs := if w ≤ 8 ∧ w ≤ bs.length then
    (wordLoop bs 0 w).map fun x => (x,emitLoop [] x w w,bs.drop w) else none
  exactBytes := by
    intro bs x out rest bytes ok
    split at ok
    · rename_i hw
      obtain ⟨v,r,_,_,e⟩ := copyRange bs [] 0 w hw.1 bytes (by simpa using hw.2)
      rw [r] at ok
      simp at ok
      rw [←ok.2.1,←ok.2.2,e]
      simp
    · contradiction

def descriptor (x : Nat) : Parser (Nat × Nat) where
  exec bs := match bs with
    | a::b::tail =>
      let tag := a%16
      let bits := payload b x
      if a < 32 ∧ tag%8 ≤ 4 ∧ bits ≤ 1023 then
        let (c,d) := emitTag tag bits
        some ((tag,b),[if a ≥ 16 then cell_rootTag c else c,d],tail)
      else none
    | _ => none
  exactBytes := by
    intro bs ab out rest bytes ok
    cases bs with
    | nil => contradiction
    | cons a t =>
      cases t with
      | nil => contradiction
      | cons b tail =>
        dsimp at ok
        split at ok
        · rename_i good
          obtain ⟨size,num,fit⟩ := good
          have p := callerDesc (a%16) b x (by omega) (bytes b (by simp)) num (Nat.not_lt_of_ge fit)
          rw [p.2] at ok
          have eq : (if a ≥ 16 then cell_rootTag (a%16) else a%16) = a := by
            unfold cell_rootTag; split <;> omega
          simp only [eq,Option.some.injEq,Prod.mk.injEq] at ok
          rw [←ok.2.1,←ok.2.2]; rfl
        · contradiction

def metadata (obs : Raw) : Parser Unit where
  exec bs := if obs.length=34 ∧ bs.take 34=obs then some ((),obs,bs.drop 34) else none
  exactBytes := by
    intro bs _ out rest _ ok
    split at ok
    · rename_i h
      simp at ok
      rw [←ok.1,←ok.2,←h.2,List.take_append_drop]
    · contradiction

def peek : Parser Raw where
  exec bs := some (bs,[],bs)
  exactBytes := by intro bs y out rest _ h; simp at h; simp [←h.2.1,h.2.2]

def done (p : Parser Unit) (bs : Raw) : Option Raw := do
  let (_,out,[]) ← p.exec bs | none
  return out

theorem identity (p : Parser Unit) (bs out : Raw) (valid : Valid bs) (h : done p bs = some out) :
    out = bs := by
  unfold done at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨r,hr,t⟩ := h
  split at t
  · rename_i o hrest
    have e := p.exactBytes _ _ _ _ valid hr
    simp at e t
    grind
  · contradiction
end CellCommand

namespace CellCommand
open CellFields CellWords CellSelectors
def smallest := 11
def largest := 65535
def oldMagic := [172,195,167,40]
def legacyMagic := [104,255,101,243]
def ordinaryMagic := [181,238,156,114]
def indexMask := 128
def crcMask := 64
def cacheMask := 32
def wmax := 4
def zmax := 8
def metaWidth := 34
def discount := 2
def tagMax := 32
def storedTag := 16
def maxRefs := 4
def maxBits := 1023
def extra := 4
def command := 261
def separator := 257
def byteMax := 255
def modes := [258,259,260]
def failure := 256
def orderedCode := 258
def sharingCode := 259
def chainsCode := 260
def rejectRoot (r n : Nat) := decide (r ≥ n)
end CellCommand

namespace CellCommand
open CellFields CellWords CellSelectors
abbrev Seal := Raw → Raw

structure Slots where
  uses : Array Nat
  heights : Array Nat

def bump (s : Slots) (i : Nat) : Slots :=
  {s with uses := s.uses.set! i (s.uses[i]! + 1)}

def update (s : Slots) (i j : Nat) : Option Slots := do
  let next := cell_depthStep s.heights[i]! s.heights[j]!
  if next=0 then none else some {(bump s j) with heights := s.heights.set! j next}

def room (n w : Nat) := n*(discount+w)-w

def accepts (total : Nat) := decide (smallest ≤ total ∧ total ≤ largest)

def hasTable (n len : Nat) := decide (len=0 ∨ len=n*metaWidth)

def stored (raw : Nat) := decide (raw ≥ storedTag)
def allowed (raw m : Nat) := decide (raw < tagMax ∧ m ≤ maxRefs)

structure Frame where
  count : Nat
  w : Nat
  z : Nat
  start : Nat
  indexed : Bool
  cache : Bool
  suffixSize : Nat
  idx : Raw
  table : Raw

def child (pl obs : Raw) (m j : Nat) : Bool :=
  pl.drop (1+32*j) |>.take 32 |>.append ((pl.drop (1+32*m+2*j)).take 2) |>.beq obs

-- The cursor is represented by the remaining bytes, including any trailer.
def record (f : Frame) (i : Nat) (s : Slots) : Parser Slots := do
  let buf ← peek
  require (2 + f.suffixSize ≤ buf.length)
  let raw := buf[0]!
  let a := raw%16
  let d := buf[1]!
  let m := a%8
  let n := (d+1)/2
  require (allowed raw m)
  let len := if stored raw then 34 else 0
  require (2+len+f.suffixSize ≤ buf.length)
  require (enough (2+len) (n+m*f.w) (buf.length-f.suffixSize) == 1)
  let x := if n=0 then 0 else buf[2+len+n-1]!
  let bits := payload d x
  require (bits ≤ maxBits)
  let _ ← descriptor x
  if stored raw then
    require (!f.table.isEmpty)
    metadata ((f.table.drop (cell_metadataSlot i)).take 34)
  let pl ← chunk n
  if a ≥ 8 then
    require (bits ≥ 8 && cell_shape (pl.head?.getD 0) bits m == 1)
  let mut st := s
  for j in [0:m] do
    let t ← number f.w
    require (edge i f.count t == 1)
    if a ≥ 8 then
      require (!f.table.isEmpty && child pl ((f.table.drop (cell_metadataSlot t)).take 34) m j)
    let some next := update st i t | return ← stop
    st := next
  if f.indexed then
    let rawIndex := (wordLoop f.idx (i*f.z) f.z).getD 0
    let left ← remaining
    let finalPos := f.start-left
    if f.cache then require (cell_cacheMatches finalPos st.uses[i]! rawIndex == 1)
    else require (cell_indexOk 0 finalPos rawIndex == 1)
  return st

def parse (trailerFn : Seal) (obs : Raw) : Parser Unit := do
  let bs ← peek
  require (accepts bs.length)
  let pre ← chunk 6
  let magic := pre.take 4
  let old := magic == oldMagic
  let legacy := old || magic == legacyMagic
  require (legacy || magic == ordinaryMagic)
  let flag := pre[4]!
  let w := flag%8
  let z := pre[5]!
  let indexed := legacy || (flag &&& indexMask != 0)
  let crc := if legacy then old else flag &&& crcMask != 0
  let cache := !legacy && (flag &&& cacheMask != 0)
  require (!cache || indexed)
  require (w != 0 && w ≤ wmax && z != 0 && z ≤ zmax && 6+3*w+z ≤ bs.length)
  let count ← number w
  require (hasTable count obs.length)
  let roots ← number w
  require (count != 0 && cell_rootCount legacy roots == 1)
  require ((← number w)==0)
  let size ← number z
  require (size ≥ room count w)
  let explicit := if legacy then 0 else roots
  let indexLen := if indexed then count*z else 0
  let suffixSize := if crc then extra else 0
  require ((← remaining) == explicit*w+indexLen+size+suffixSize)
  let mut st : Slots := ⟨Array.replicate count 0, Array.replicate count 0⟩
  for _ in [0:explicit] do
    let r ← number w
    require (!rejectRoot r count)
    st := bump st r
  let idx ← chunk indexLen
  let f : Frame := ⟨count,w,z,← remaining,indexed,cache,suffixSize,idx,obs⟩
  for i in [0:count] do
    st ← record f i st
  require ((← remaining)==suffixSize)
  if crc then
    let trailer ← chunk suffixSize
    require (trailerFn (bs.take (bs.length-suffixSize)) == trailer)

def decode (trailerFn : Seal) (bs obs : Raw) := done (parse trailerFn obs) bs

theorem success (trailerFn : Seal) (bs obs out : Raw) (good : Valid bs)
    (ok : decode trailerFn bs obs = some out) : out = bs :=
  identity _ _ _ good ok

theorem result (trailerFn : Seal) (bs obs : Raw) (good : Valid bs) :
    decode trailerFn bs obs = some bs ∨ decode trailerFn bs obs = none := by
  cases eq : decode trailerFn bs obs with
  | none => exact .inr rfl
  | some out => rw [success _ _ _ _ good eq];exact .inl rfl

theorem checkRoom (n w : Nat) (pos : n > 0) (_width : 1 ≤ w ∧ w ≤ 4) :
    room n w = n*2+(n-1)*w ∧ n*2 ≤ room n w := by
  unfold room discount
  rw [Nat.mul_add, Nat.sub_mul, Nat.one_mul]
  have hw := Nat.mul_le_mul_right w pos
  omega

theorem alloc (n w size : Nat) (pos : n > 0) (width : 1 ≤ w ∧ w ≤ 4)
    (small : size ≤ 65535) (ok : size ≥ room n w) : n ≤ 32767 := by
  have := (checkRoom n w pos width).2
  omega
end CellCommand

namespace CellCommand
open CellFields CellSelectors

structure Arg where
  mode : Nat := 0
  table : Bool := false
  bytes : Raw := []
  obs : Raw := []
  deriving Repr,DecidableEq

inductive State
  | active (a : Arg)
  | listing
  | fault
  deriving Repr,DecidableEq

def initial := State.active {}

-- Argument tokens are already numeric. A malformed control sequence enters fault.
def advance (s : State) (x : Nat) : State :=
  match s with
  | .active a =>
    let start := a.mode == 0 && a.bytes.isEmpty && !a.table
    if x == command && start then .listing
    else if modes.contains x && start then .active {a with mode := x}
    else if x == separator && !a.table && a.mode == 0 then .active {a with table := true}
    else if x > byteMax then .fault
    else if a.table then .active {a with obs := a.obs ++ [x]}
    else .active {a with bytes := a.bytes ++ [x]}
  | x => x

def scan (a : Arg) : Raw → State
  | [] => .active a
  | x::xs =>
    if a.mode=0 ∧ a.table=false ∧ a.bytes=[] ∧ x=261 then .listing
    else if a.mode=0 ∧ a.table=false ∧ a.bytes=[] ∧ x ∈ [258,259,260] then
      scan {a with mode := x} xs
    else if a.mode=0 ∧ a.table=false ∧ x=257 then scan {a with table := true} xs
    else if x < 256 then
      if a.table then scan {a with obs := a.obs ++ [x]} xs else scan {a with bytes := a.bytes ++ [x]} xs
    else .fault

theorem halt (s : State) (rest : Raw) (h : s=.fault ∨ s=.listing) :
    rest.foldl advance s = s := by
  induction rest with
  | nil => rfl
  | cons x xs ih => rcases h with rfl|rfl <;> exact ih

theorem agree (a : Arg) (xs : Raw) : xs.foldl advance (.active a) = scan a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,scan]
    simp only [advance,command,separator,modes,byteMax,Bool.and_eq_true,beq_iff_eq,
      Bool.not_eq_true', List.isEmpty_iff, List.contains_iff_mem]
    by_cases ls : a.mode=0 ∧ a.table=false ∧ a.bytes=[] ∧ x=261
    · rw [ite_eq_left_iff.mpr (fun _ => by grind)]
      simp [ls.1,ls.2.1,ls.2.2.1,ls.2.2.2,halt State.listing _ (.inr rfl)]
    have ne : ¬ (x=261 ∧ (a.mode=0 ∧ a.bytes=[]) ∧ a.table=false) := by grind
    have mo : (x ∈ [258,259,260] ∧ (a.mode=0 ∧ a.bytes=[]) ∧ a.table=false) ↔
        a.mode=0 ∧ a.table=false ∧ a.bytes=[] ∧ x ∈ [258,259,260] := by grind
    have sp : (x=257 ∧ a.table=false) ∧ a.mode=0 ↔ a.mode=0 ∧ a.table=false ∧ x=257 := by grind
    rw [ite_eq_right ne,ite_eq_right ls]
    simp only [mo,sp]
    split
    · apply ih
    split
    · apply ih
    by_cases high : x>255
    · simp only [high,show ¬ x<256 by omega,↓reduceIte]
      exact halt _ _ (.inl rfl)
    · simp only [high,show x<256 by omega,↓reduceIte]
      split <;> apply ih

abbrev Route := Nat → Raw → Option Raw
def dispatch (k : Route) (mode : Nat) (bs : Raw) (r : Option Raw) : Option Raw :=
  if r.isSome then
    let r := if mode=orderedCode then k 258 bs else r
    let r := if mode=sharingCode then k 259 bs else r
    if mode=chainsCode then k 260 bs else r
  else r

def select (k : Route) (mode : Nat) (bs : Raw) (r : Option Raw) :=
  r.bind fun out => if mode ∈ [258,259,260] then k mode bs else some out

theorem route (k : Route) (mode : Nat) (bs : Raw) (r : Option Raw) :
    dispatch k mode bs r = select k mode bs r := by
  cases r with
  | none => rfl
  | some out =>
    simp [dispatch,select,orderedCode,sharingCode,chainsCode]
    grind

def enumerate (fn : Nat → Nat → Nat) :=
  (List.range 256).flatMap fun d => (List.range 256).map fun x => fn d x

def finish (f : Seal) (k : Route) : State → Option Raw
  | .fault => none
  | .listing => some (enumerate payload)
  | .active a => some ((dispatch k a.mode a.bytes (decode f a.bytes a.obs)).getD [failure])

def spec (f : Seal) (k : Route) : State → Option Raw
  | .fault => none
  | .listing => some (enumerate cell_payloadBits)
  | .active a => some ((select k a.mode a.bytes (decode f a.bytes a.obs)).getD [256])

def mainOut (f : Seal) (k : Route) (tokens : Raw) := finish f k (tokens.foldl advance initial)

theorem allTokens (f : Seal) (k : Route) (tokens : Raw) :
    mainOut f k tokens = spec f k (scan {} tokens) := by
  unfold mainOut initial
  rw [agree]
  cases scan {} tokens with
  | fault => rfl
  | listing =>
    have h : payload = cell_payloadBits := by funext d x;exact payloadExact d x
    simp only [finish,spec,h]
  | active a => simp only [finish,spec,route,failure]

theorem literal (a : Arg) (xs : Raw) (good : Valid xs) :
    xs.foldl advance (.active a) = .active
      (if a.table then {a with obs := a.obs++xs} else {a with bytes := a.bytes++xs}) := by
  induction xs generalizing a with
  | nil => cases a; simp
  | cons x xs ih =>
    have lt := good x (by simp)
    have rest : Valid xs := fun j h => good j (by simp [h])
    have advanceByte : advance (.active a) x =
        .active (if a.table then {a with obs := a.obs++[x]} else {a with bytes := a.bytes++[x]}) := by
      have no : x ∉ [258,259,260] := by simp;omega
      simp [advance,command,modes,byteMax,separator,no,show x≠261 by omega,show x≠257 by omega,
        show ¬ x>255 by omega]
      split <;> rfl
    rw [List.foldl_cons,advanceByte,ih _ rest]
    cases h : a.table <;> simp

theorem ordinary (f : Seal) (k : Route) (bs : Raw) (valid : Valid bs) :
    mainOut f k bs = some ((decode f bs []).getD [256]) := by
  unfold mainOut initial
  rw [literal _ _ valid]
  simp [finish,route,select,failure]

theorem withTable (f : Seal) (k : Route) (bs obs : Raw) (valid : Valid bs) (good : Valid obs) :
    mainOut f k (bs ++ 257::obs) = some ((decode f bs obs).getD [256]) := by
  unfold mainOut initial
  rw [List.foldl_append,literal _ _ valid,List.foldl_cons]
  simp only [Bool.false_eq_true,↓reduceIte,List.nil_append]
  change finish f k (obs.foldl advance (.active {bytes := bs,table := true})) = _
  rw [literal _ _ good]
  simp [finish,route,select,failure]
end CellCommand

namespace CellCommand
open CellFields CellWords CellSelectors

theorem clean (p : Parser Unit) (xs : Raw) (_ok : Valid xs) :
    done p xs = some xs ↔ p.exec xs = some ((),xs,[]) := by
  constructor
  · intro h
    unfold done at h
    simp only [bind,Option.bind_eq_some_iff] at h
    obtain ⟨r,hr,e⟩ := h
    split at e
    · simp at e; grind
    · contradiction
  · intro h
    simp [done,h]

theorem rejected (f : Seal) (xs obs : Raw) (ok : Valid xs) :
    decode f xs obs = none ↔ (parse f obs).exec xs ≠ some ((),xs,[]) := by
  have e := clean (parse f obs) xs ok
  change decode f xs obs = some xs ↔ _ at e
  have r := result f xs obs ok
  grind

theorem crossing (a m d w stop : Nat) (reach : a ≤ stop) :
    enough a ((d+1)/2+m*w) stop = enough 0 ((d+1)/2+m*w) (stop-a) := by
  unfold enough
  repeat' first | omega | split

theorem numberExact (xs : Raw) (w : Nat) (ok : Valid xs) (bound : w ≤ 8) :
    (number w).exec xs =
      (Cells.Wide.consume w xs).map fun r => (r.1,xs.take w,r.2) := by
  by_cases room : w ≤ xs.length
  · obtain ⟨x,h,_,_,p⟩ := copyRange xs [] 0 w bound ok (by simpa using room)
    have read := readAt xs 0 w bound ok
    rw [h] at read
    simp only [List.drop_zero,Nat.zero_add,Option.map_some] at read
    simp [number,bound,room,h,p,read]
  · have no := (wordRoom w xs).mpr (by omega)
    simp [number,no,room]

theorem metadataExact (xs obs : Raw) :
    (metadata obs).exec xs = some ((),obs,xs.drop 34) ↔ obs.length=34 ∧ xs.take 34=obs := by
  simp [metadata]

theorem depth (p h : Nat) (v : h ≤ 1024) :
    (cell_depthStep p h = 0 ↔ p ≥ 1024) ∧
    (p < 1024 → cell_depthStep p h = max (p+1) h) ∧ cell_depthStep p h ≤ 1024 := by
  unfold cell_depthStep
  repeat' first | omega | split

theorem cache (a i stored : Nat) :
    (cell_cacheMatches a i stored = 1 ↔ stored=2*a+(if i>1 then 1 else 0)) ∧
    (cell_indexOk 0 a stored = 1 ↔ stored=a) := by
  unfold cell_cacheMatches cell_cached cell_indexOk
  repeat' first | omega | split

theorem roots (old : Bool) (r n i : Nat) :
    (cell_rootCount old r=1 ↔ if old then r=1 else 0<r) ∧
    (!rejectRoot i n = true ↔ i<n) := by
  cases old <;> simp [cell_rootCount,rejectRoot] <;> omega

theorem branch (f : Seal) (k : Route) (bs : Raw) (m : Nat)
    (valid : Valid bs) (mode : m ∈ [258,259,260]) :
    mainOut f k (m::bs) =
      some (((decode f bs []).bind fun _ => k m bs).getD [256]) := by
  have front : advance initial m = .active {mode := m} := by
    simp at mode
    rcases mode with rfl|rfl|rfl <;> rfl
  rw [mainOut,List.foldl_cons,front,literal _ _ valid]
  simp [finish,route,select,mode,failure]

theorem block (f : Seal) (k : Route) (bs : Raw) (m : Nat)
    (valid : Valid bs) (mode : m ∈ [258,259,260]) (h : decode f bs [] = none) :
    mainOut f k (m::bs) = some [256] := by
  rw [branch _ _ _ _ valid mode,h];rfl

theorem bypass (f : Seal) (k : Route) (xs : Raw) :
    mainOut f k (261::xs) = some (enumerate payload) := by
  rw [mainOut,List.foldl_cons,show advance initial 261 = .listing by rfl,
      halt .listing _ (.inr rfl)]
  rfl

theorem validSentinel (bs : Raw) (h : Valid bs) : bs ≠ [256] := by
  intro eq
  subst bs
  have := h 256 (by simp)
  omega
end CellCommand

namespace CellCommand
-- At the checksum call the driver reads the bytes already written.
-- The decoder uses the corresponding prefix of the original buffer.
theorem trailerInput {α : Type} (p : Parser α) (bs out rest : Raw) (x : α)
    (valid : Valid bs) (ok : p.exec bs = some (x,out,rest)) (suffix : rest.length = 4) :
    CellTrailer.trailer out = Cells.Frame.checksum (bs.take (bs.length - 4)) := by
  have partition := p.exactBytes _ _ _ _ valid ok
  rw [CellTrailer.exactTrailer,←partition,List.length_append,suffix,Nat.add_sub_cancel,List.take_left]

def project : Route
  | 258 => CellOrder.run
  | 259 => CellGraphs.Share.run
  | 260 => CellGraphs.Chain.run
  | _ => fun _ => none

def canonical : Route
  | 258 => Cells.Order.canonical
  | 259 => Cells.Sharing.canonical
  | 260 => Cells.Chains.canonical
  | _ => fun _ => none

theorem layouts : project = canonical := by
  funext k bs
  unfold project canonical
  split
  · exact CellOrder.wireAll bs
  · exact CellGraphs.Share.wire bs
  · exact CellGraphs.Chain.wire bs
  · rfl

def run (xs : Raw) := mainOut CellTrailer.trailer project xs

theorem dispatchExact (xs : Raw) :
    run xs = spec Cells.Frame.checksum canonical (scan {} xs) := by
  rw [run,layouts,show CellTrailer.trailer = Cells.Frame.checksum from funext CellTrailer.exactTrailer,allTokens]

theorem special (bs : Raw) (m : Nat) (valid : Valid bs) (mode : m ∈ [258,259,260]) :
    run (m::bs) = some (((decode Cells.Frame.checksum bs []).bind fun _ => canonical m bs).getD [256]) := by
  rw [run,layouts,show CellTrailer.trailer = Cells.Frame.checksum from funext CellTrailer.exactTrailer,
    branch _ _ _ _ valid mode]

theorem answer (bs obs : Raw) (valid : Valid bs) :
    (decode CellTrailer.trailer bs obs).getD [256] =
      if (parse Cells.Frame.checksum obs).exec bs = some ((),bs,[]) then bs else [256] := by
  rw [show CellTrailer.trailer = Cells.Frame.checksum from funext CellTrailer.exactTrailer]
  split
  · rename_i h
    have ok := (clean _ _ valid).mpr h
    rw [decode,ok]; rfl
  · rename_i h
    rw [(rejected _ _ _ valid).mpr h];rfl

theorem byteCommand (bs : Raw) (valid : Valid bs) :
    run bs = some (if (parse Cells.Frame.checksum []).exec bs = some ((),bs,[]) then bs else [256]) := by
  rw [run,ordinary _ _ _ valid,answer _ _ valid]

theorem observedCommand (bs obs : Raw) (valid : Valid bs) (good : Valid obs) :
    run (bs ++ 257::obs) =
      some (if (parse Cells.Frame.checksum obs).exec bs = some ((),bs,[]) then bs else [256]) := by
  rw [run,withTable _ _ _ _ valid good,answer _ _ valid]

#guard run [257,257] == none
#guard run [258,1] == some [256]
#guard run [181,238,156,114,1,1,1,1,0,2,0,0,0] == some [181,238,156,114,1,1,1,1,0,2,0,0,0]
#guard run [181,238,156,114,1,1,1,1,0,2,0,0,0,257,1] == some [256]
#guard run [258,181,238,156,114,1,1,3,2,0,11,0,1,1,2,65,2,1,2,66,2,0,2,67] ==
  some [181,238,156,114,1,1,3,2,0,11,1,0,1,2,66,2,1,2,65,2,0,2,67]

end CellCommand

#print axioms CellCommand.identity
#print axioms CellCommand.success
#print axioms CellCommand.result
#print axioms CellCommand.checkRoom
#print axioms CellCommand.alloc
#print axioms CellCommand.halt
#print axioms CellCommand.agree
#print axioms CellCommand.route
#print axioms CellCommand.allTokens
#print axioms CellCommand.literal
#print axioms CellCommand.ordinary
#print axioms CellCommand.withTable
#print axioms CellCommand.clean
#print axioms CellCommand.rejected
#print axioms CellCommand.crossing
#print axioms CellCommand.numberExact
#print axioms CellCommand.metadataExact
#print axioms CellCommand.depth
#print axioms CellCommand.cache
#print axioms CellCommand.roots
#print axioms CellCommand.branch
#print axioms CellCommand.block
#print axioms CellCommand.bypass
#print axioms CellCommand.validSentinel
#print axioms CellCommand.trailerInput
#print axioms CellCommand.layouts
#print axioms CellCommand.dispatchExact
#print axioms CellCommand.special
#print axioms CellCommand.answer
#print axioms CellCommand.byteCommand
#print axioms CellCommand.observedCommand
