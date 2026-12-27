import AppliedPath
namespace Recovery.SessionWrite
open AppliedPath

-- A physical record uses an observed sequence number and opaque byte strings.
abbrev Entry := Nat × String × String
abbrev Table := String → Option String

def field (e : Entry) := (e.2.1, some e.2.2)

def accept (key val : String) (seq : Nat) : List Entry → Bool
  | [] => true
  | e :: es => e == (seq+1,key,val) && accept key val (seq+1) es

def assign (kv : Table) (key val : String) : Table :=
  fun k => if k = key then some val else kv k

theorem retained (kv : Table) (key val : String) :
    assign kv key val = kv ↔ kv key = some val := by
  constructor
  · intro h
    rw [← h]
    simp [assign]
  · intro h
    funext k
    by_cases eq : k = key <;> simp [assign,eq,h]

theorem recorded (key val : String) (seq : Nat) (xs : List Entry)
    (ok : accept key val seq xs = true) :
    ∀ e ∈ xs, e.2 = (key,val) := by
  induction xs generalizing seq with
  | nil => simp
  | cons a xs ih =>
    simp [accept] at ok
    intro e he
    rcases List.mem_cons.mp he with rfl|t
    · rw [ok.1]
    · exact ih _ ok.2 _ t

theorem effect (key val : String) (kv : Table) (seq : Nat) (a : Entry) (xs : List Entry)
    (ok : accept key val seq (a::xs) = true) :
    (a::xs).foldl (write field) (Disk.mk kv seq) = ⟨assign kv key val,seq+(a::xs).length⟩ := by
  have all := recorded key val seq _ ok
  have first := all a (by simp)
  have head : write field (Disk.mk kv seq) a = Disk.mk (assign kv key val) (seq+1) := by
    simp [write,field,first]
    rfl
  have stable : Stable field (assign kv key val) xs := by
    intro e he
    simp [field,all e (by simp [he]),assign]
  rw [List.foldl_cons,head,onePass _ _ _ _ stable,List.length_cons]
  congr 1
  omega

theorem unchangedIff (key val : String) (kv : Table) (seq : Nat) (a : Entry) (xs : List Entry)
    (ok : accept key val seq (a::xs) = true) :
    ((a::xs).foldl (write field) (Disk.mk kv seq)).kv = kv ↔ kv key = some val := by
  rw [effect _ _ _ _ _ _ ok]
  exact retained ..

theorem split (key val : String) (kv : Table) (seq : Nat) (a : Entry) (xs ys : List Entry)
    (ok : accept key val seq ((a::xs)++ys) = true) :
    ys.foldl (write field) ((a::xs).foldl (write field) (Disk.mk kv seq)) =
      ⟨assign kv key val,seq+(a::xs).length+ys.length⟩ := by
  rw [← List.foldl_append]
  have h := effect key val kv seq a (xs++ys) ok
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem comparable (key val : String) (kv : Table) (seq : Nat) (a b : Entry) (xs ys : List Entry)
    (l : accept key val seq (a::xs) = true) (r : accept key val seq (b::ys) = true) :
    let s := (a::xs).foldl (write field) (Disk.mk kv seq)
    let t := (b::ys).foldl (write field) (Disk.mk kv seq)
    s.kv = t.kv ∧ s.seq + ys.length = t.seq + xs.length := by
  rw [effect _ _ _ _ _ _ l,effect _ _ _ _ _ _ r]
  simp only [List.length_cons]
  exact ⟨trivial,by omega⟩

-- One nonempty startup log determines the stored value, even when absent
-- initially. Later runs have the same fixed path and write per successor.
theorem restart {α : Type} (v : View α) (anchor : α) (xs : List α)
    (key val : String) (kv : Table) (seq fuel n : Nat) (a : Entry) (tail : List Entry)
    (path : walk v fuel anchor = some xs)
    (size : (a :: tail).length = xs.length)
    (ok : accept key val seq (a :: tail) = true) :
    boots v anchor (fun _ => (key, some val)) fuel n
      ((a :: tail).foldl (write field) (Disk.mk kv seq)) =
      some ⟨assign kv key val, seq + (n + 1) * xs.length⟩ := by
  obtain ⟨routeOk,enough⟩ := (exactWalk ..).mp path
  have stable : Stable (fun _ : α => (key, some val)) (assign kv key val) xs := by
    intro x _
    simp [assign]
  rw [effect _ _ _ _ _ _ ok,size,repeated _ _ _ _ _ _ _ _ routeOk enough stable]
  simp [Nat.succ_mul,Nat.add_assoc,Nat.add_comm]

private def sample : View Nat := ⟨fun i => some (i + 1), fun i => i ≤ 7⟩
private def rows : List Entry := (List.range 6).map fun i => (i + 2,"key","empty")
private def saved := rows.foldl (write field) (Disk.mk (fun _ => none) 1)
#guard accept "key" "empty" 1 rows
#guard (boots sample 1 (fun _ => ("key",some "empty")) 6 2 saved).map
  (fun s => (s.seq,s.kv "key")) == some (19,some "empty")

#guard accept "k" "v" 1 [(2,"k","v"),(3,"k","v")]
#guard !accept "k" "v" 1 [(2,"k","v"),(2,"k","v")]
#guard !accept "k" "v" 1 [(2,"k","v"),(3,"k","other")]
#guard assign (fun _ => none) "k" "v" "k" == some "v"
#guard assign (fun _ => none) "k" "v" "other" == none
end Recovery.SessionWrite
#print axioms Recovery.SessionWrite.retained
#print axioms Recovery.SessionWrite.recorded
#print axioms Recovery.SessionWrite.effect
#print axioms Recovery.SessionWrite.unchangedIff
#print axioms Recovery.SessionWrite.split
#print axioms Recovery.SessionWrite.comparable
#print axioms Recovery.SessionWrite.restart
