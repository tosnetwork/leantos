import Recovery

namespace Recovery.PartialCleanup

-- A durable intent covers the whole directory while children disappear.
structure Disk where
  record : Bool
  directory : Bool
  children : List Nat
  deriving DecidableEq

-- 0 retains both, 1 retains the intent, 2 has cleared it.
def pos (d : Disk) := if !d.record then 2 else if d.directory then 0 else 1
def partialCut (d : Disk) (cuts : List Nat) :=
  if d.record && d.directory then {d with children := d.children.filter fun i => !(cuts.contains i)}
  else d

def absent (d : Disk) (admitted gone : Bool) :=
  if d.record && admitted && gone then {d with directory := false, children := []} else d
def clear (d : Disk) (safe synced : Bool) :=
  if d.record && !d.directory && safe && synced then {d with record := false} else d

theorem cut (d : Disk) (cuts : List Nat) :
    pos (partialCut d cuts) = pos d ∧ (partialCut d cuts).record = d.record ∧
    (partialCut d cuts).directory = d.directory := by
  unfold partialCut
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem exactChildren (xs cuts : List Nat) (i : Nat) :
    i ∈ (partialCut ⟨true,true,xs⟩ cuts).children ↔ i ∈ xs ∧ i ∉ cuts := by
  simp [partialCut]

theorem retry (xs cuts more : List Nat) :
    partialCut (partialCut ⟨true,true,xs⟩ cuts) more =
    partialCut ⟨true,true,xs⟩ (cuts ++ more) := by
  simp [partialCut,List.filter_filter,Bool.and_comm]

theorem retain (xs cuts : List Nat) (s d : Bool) :
    let t := partialCut ⟨true,true,xs⟩ cuts
    clear t s d = t ∧ pos t = 0 := by simp [clear,partialCut,pos]

theorem b1 (d : Disk) (admitted gone : Bool) :
    pos (absent d admitted gone) =
      Recovery.advance 2 (pos d) ⟨0,admitted,gone⟩ := by
  rcases d with ⟨r,p,xs⟩
  cases r <;> cases p <;> cases admitted <;> cases gone <;> simp [pos,absent,Recovery.advance]

theorem erase (d : Disk) (safe synced : Bool) :
    pos (clear d safe synced) =
      Recovery.advance 2 (pos d) ⟨1,safe,synced⟩ := by
  rcases d with ⟨r,p,xs⟩
  cases r <;> cases p <;> cases safe <;> cases synced <;> simp [pos,clear,Recovery.advance]

theorem completed (xs cuts : List Nat) :
    let t := absent (partialCut ⟨true,true,xs⟩ cuts) true true
    t = ⟨true,false,[]⟩ ∧ absent t true true = t ∧
      clear t true true = ⟨false,false,[]⟩ := by exact ⟨rfl,rfl,rfl⟩

-- After the two deliveries have closed, each lease is in custody (2)
-- until released (0). The second lease covers both blocks. A false
-- selector addresses the first lease. One restart precedes each step.
structure Snapshot where
  inc : Nat
  source : Bool
  phase : Nat
  aClose : Nat
  bClose : Nat
  a : Nat
  b : Nat

def reopen (s : Snapshot) := {s with inc := s.inc + 1}
def remove (s : Snapshot) := if s.phase = 1 then {s with source := false} else s
def deleted (s : Snapshot) :=
  if s.phase = 1 ∧ s.source = false then {s with phase := 2} else s
def b2 (s : Snapshot) :=
  if s.phase = 2 ∧ s.source = false ∧ s.aClose = 2 ∧ s.bClose = 2
  then {s with phase := 3, aClose := 0, bClose := 0} else s
def dropOne (s : Snapshot) (which : Bool) :=
  if which then (if s.bClose = 0 then {s with b := 0} else s)
  else (if s.aClose = 0 then {s with a := 0} else s)
def finish (s : Snapshot) :=
  if s.phase = 3 ∧ s.a = 0 ∧ s.b = 0 ∧ s.aClose = 0 ∧ s.bClose = 0
  then {s with phase := 4} else s
def live (n : Nat) := if n = 0 then 0 else 1
def shared (s : Snapshot) := live s.a + live s.b
def exclusive (s : Snapshot) := live s.b

def image (s : Snapshot) : Disk := ⟨s.phase != 4,s.source,[]⟩

theorem retained (s : Snapshot) (h : s.phase = 1) (p : s.source = true) :
    pos (image s) = 0 ∧ image (remove (reopen s)) = absent (image s) true true ∧
    pos (image (b2 (deleted (remove s)))) = 1 := by
  simp [pos,image,absent,reopen,remove,deleted,b2,h,p]
  split <;> rfl

def trace (s : Snapshot) (i : Bool) :=
  let t := remove (reopen s)
  let d := deleted (remove (reopen t))
  let b := b2 (reopen d)
  let a := dropOne (reopen b) i
  let r := dropOne (reopen a) i
  let z := dropOne (reopen r) (!i)
  [s,t,d,b,a,r,z,finish (reopen z)]

-- Incarnation, position, two close states and two block reference counts.
def obs (s : Snapshot) :=
  [s.inc, (pos (image s)),s.aClose,s.bClose,shared s,exclusive s]

def init : Snapshot := ⟨5,true,1,2,2,2,2⟩

theorem leases (i : Bool) :
    (trace init i).map obs =
      [[5,0,2,2,2,1],[6,1,2,2,2,1],[7,1,2,2,2,1],[8,1,0,0,2,1],
       [9,1,0,0,1,(!i).toNat],[10,1,0,0,1,(!i).toNat],[11,1,0,0,0,0],[12,2,0,0,0,0]] := by
  cases i <;> simp [trace,init,remove,reopen,deleted,b2,dropOne,finish,obs,pos,image,shared,exclusive,live]

-- The three bits select the two receipts and CURRENT. Only the
-- directory and record observations are common to both implementations.
def readback (d : Disk) := [d.record.toNat,d.directory.toNat]

def prediction (i : Bool) (mask : Nat) :=
  let cuts := [0,1,2].filter fun j => mask.testBit j
  let s := partialCut ⟨true,true,[0,1,2]⟩ cuts
  let t := absent s true true
  [s.children, [s,t,clear t true true].flatMap readback, (trace init i).flatMap obs]

#eval IO.println ("partial-cleanup " ++ toString
  ([false,true].flatMap fun i => (List.range 8).map (prediction i)))


-- Authentication produces an opaque runtime identity. Digest equality and
-- the decision to trust the recovered history are external observations.
structure Pin where
  runtime : Nat
  manifest : Nat
  inventory : Nat
  deriving DecidableEq

structure Association where
  delivery : Nat
  closeGeneration : Nat
  leaseGeneration : Nat
  dependencyDigest : Nat
  bindingDigest : Nat
  deriving DecidableEq

structure Close where
  link : Association
  released : Bool
  authenticated : Option Nat
  deriving DecidableEq

structure Restart where
  authenticated : Option Nat
  closes : List Close

-- Verify searches by delivery ID, independently of the order of the
-- close records. A mismatched first hit cannot be repaired by a later hit.
def lookup (rows : List Close) (a : Association) :=
  rows.find? fun c => c.link.delivery == a.delivery

def matchesClose (id : Nat) (rows : List Close) (a : Association) :=
  match lookup rows a with
  | none => false
  | some c => c.released && decide (c.link = a) && decide (c.authenticated = some id)

theorem matchExact (id : Nat) (rows : List Close) (a : Association) :
    matchesClose id rows a = true ↔ lookup rows a = some ⟨a,true,some id⟩ := by
  unfold matchesClose
  cases lookup rows a with
  | none => simp
  | some c =>
    cases c
    simp [and_assoc,and_left_comm]

def required (links : List Association) (s : Snapshot) :=
  if s.phase = 1 ∨ s.phase = 2 then links else []

def admits (id : Nat) (links : List Association) (s : Snapshot) (r : Restart) :=
  decide (r.authenticated = some id) && (required links s).all (matchesClose id r.closes)

theorem verified (id : Nat) (links : List Association) (s : Snapshot) (r : Restart) :
    admits id links s r = true ↔
      r.authenticated = some id ∧
      ∀ a ∈ required links s, lookup r.closes a = some ⟨a,true,some id⟩ := by
  simp [admits,List.all_eq_true,matchExact]

def gate (id : Nat) (links : List Association) (s : Snapshot) (r : Restart) (next : Snapshot) :=
  if admits id links s r then next else s

theorem failClosed (id : Nat) (links : List Association) (s next : Snapshot) (r : Restart)
    (bad : r.authenticated ≠ some id ∨
      ∃ a ∈ required links s, lookup r.closes a ≠ some ⟨a,true,some id⟩) :
    gate id links s r next = s := by
  unfold gate
  split
  · rename_i ok
    obtain ⟨auth,all⟩ := (verified _ _ _ _).mp ok
    rcases bad with h | ⟨a,ha,h⟩
    · exact (h auth).elim
    · exact (h (all a ha)).elim
  · rfl

theorem beforeRemoval (id : Nat) (links : List Association) (r : Restart)
    (xs : List Nat) (gone : Bool) :
    pos (image (gate id links init r (if gone then remove (reopen init) else init))) =
      Recovery.advance 2 (pos (partialCut ⟨true,true,xs⟩ xs))
        ⟨0,admits id links init r,gone⟩ := by
  cases h : admits id links init r <;> cases gone <;>
    simp only [gate,h] <;> rfl

def checkpoints (first : Bool) := (trace init first).take 7

theorem recheckSchedule (links : List Association) (first : Bool) :
    (checkpoints first).map (required links) = [links,links,links,[],[],[],[]] := by
  cases first <;> simp [checkpoints,trace,init,required,remove,reopen,deleted,b2,dropOne,finish]

def auditRestarts (online cold : Pin) (links : List Association) (first : Bool)
    (reads : List Restart) :=
  decide (online = cold ∧ reads.length = 7) &&
    ((checkpoints first).zip reads).all (fun p => admits cold.runtime links p.1 p.2)

theorem allRestarts (online cold : Pin) (links : List Association) (first : Bool)
    (reads : List Restart) :
    auditRestarts online cold links first reads = true ↔
      online = cold ∧ reads.length = 7 ∧
      ∀ p ∈ (checkpoints first).zip reads, p.2.authenticated = some online.runtime ∧
        ∀ a ∈ required links p.1, lookup p.2.closes a = some ⟨a,true,some online.runtime⟩ := by
  by_cases eq : online = cold
  · subst cold
    simp [auditRestarts,List.all_eq_true,verified]
  · simp [auditRestarts,eq]

theorem everySession (online cold : Pin) (links : List Association) (first : Bool)
    (reads : List Restart) (ok : auditRestarts online cold links first reads = true)
    (r : Restart) (hr : r ∈ reads) : r.authenticated = some online.runtime := by
  obtain ⟨_,len,all⟩ := (allRestarts _ _ _ _ _).mp ok
  have full : reads.length ≤ (checkpoints first).length := by
    have count := congrArg List.length (recheckSchedule links first)
    simp only [List.length_map] at count
    rw [len,count]
    exact Nat.le_refl 7
  rw [← List.map_snd_zip full] at hr
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp hr
  exact (all _ h).1

-- Synthetic labels for two links, in opposite lookup order. No private
-- recovery corpus is needed to replay these examples.
private def pin : Pin := ⟨1,2,3⟩
private def a : Association := ⟨4,5,6,7,8⟩
private def b : Association := ⟨9,10,11,12,13⟩
private def ca : Close := ⟨a,true,some 1⟩
private def cb : Close := ⟨b,true,some 1⟩
private def early : Restart := ⟨some 1,[cb,ca]⟩
private def late : Restart := ⟨some 1,[]⟩
private def sample := [early,early,early,late,late,late,late]

#guard auditRestarts pin pin [a,b] false sample
#guard auditRestarts pin pin [a,b] true sample
#guard !auditRestarts pin {pin with inventory := 0} [a,b] false sample
#guard !auditRestarts {pin with runtime := 0} pin [a,b] true sample
#guard !auditRestarts pin {pin with manifest := 0} [a,b] false sample
#guard !auditRestarts pin pin [a,b] false (sample.take 6)
#guard !auditRestarts pin pin [a,b] true (sample ++ [late])
#guard !auditRestarts pin pin [a,b] true (sample.set 4 ⟨some 0,[]⟩)
#guard !auditRestarts pin pin [a,b] false (sample.set 6 ⟨none,[]⟩)
#guard !auditRestarts pin pin [a,b] false (sample.set 2 ⟨some 1,[cb,cb]⟩)
#guard !matchesClose 1 [{ca with released := false},ca] a
#guard !matchesClose 1 [{ca with authenticated := some 0}] a
#guard !matchesClose 1 [ca] {a with leaseGeneration := 0}
#guard !matchesClose 1 [ca] {a with closeGeneration := 0}
#guard !matchesClose 1 [ca] {a with bindingDigest := 0}
#guard !matchesClose 1 [ca] {a with dependencyDigest := 0}

end Recovery.PartialCleanup
#print axioms Recovery.PartialCleanup.cut
#print axioms Recovery.PartialCleanup.exactChildren
#print axioms Recovery.PartialCleanup.retry
#print axioms Recovery.PartialCleanup.retain
#print axioms Recovery.PartialCleanup.b1
#print axioms Recovery.PartialCleanup.erase
#print axioms Recovery.PartialCleanup.completed
#print axioms Recovery.PartialCleanup.retained
#print axioms Recovery.PartialCleanup.leases
#print axioms Recovery.PartialCleanup.matchExact
#print axioms Recovery.PartialCleanup.verified
#print axioms Recovery.PartialCleanup.failClosed
#print axioms Recovery.PartialCleanup.beforeRemoval
#print axioms Recovery.PartialCleanup.recheckSchedule
#print axioms Recovery.PartialCleanup.allRestarts
#print axioms Recovery.PartialCleanup.everySession
